
// This is a Magma file accompanying the paper

// VISIBLE 3-TORSION IN THE TATE-SHAFAREVICH GROUP OF A GENUS 2 JACOBIAN
// by TOM FISHER and LAZAR RADICEVIC

// The file gives some details of the formulae, algorithms, proofs and examples
// in the paper - in roughly the order of the paper. It is intended to help
// humans in checking the claims of the paper.

// Since all claims are checked using the "assert" statement, the file
// produces very little output. The sections are referenced by number, so
// searching for e.g. "Section 4" will give results relating to that section.

// Version: December 2026

QQ := Rationals();
MC := MonomialCoefficient;
Id := IdentityMatrix;
Deriv := Derivative;

S9 := SymmetricGroup(9);
ii2 := [[a,b] : a,b in [1..9] | a lt b];
ii3 := [[a,b,c] : a,b,c in [1..9] | a lt b and b lt c];
ii4 := [[a,b,c,d] : a,b,c,d in [1..9] | a lt b and b lt c and c lt d];

// We represent trivectors as polynomials, on the understanding that
// "vi*vj*vk" means "vi ^ vj ^ vk" when i < j < k.

// Extracting the coefficients of a trivector

function Eltseq_trivec(phi)
  R := Parent(phi);
  mons := [R.i*R.j*R.k : i,j,k in [1..9] | i lt j and j lt k];
  return [MC(phi,m): m in mons];
end function;

// Converting a trivector to a 9 by 9 alternating matrix of linear forms
// as described in Equation (2.3)

function AlternatingMatrix(phi)
  R := Parent(phi);
  coeffs := Eltseq_trivec(phi);
  M := ZeroMatrix(R,9,9);
  for i in [1..#ii3] do
    a,b,c := Explode(ii3[i]);
    M[a,b] +:= coeffs[i]*R.c;
    M[b,c] +:= coeffs[i]*R.a;
    M[c,a] +:= coeffs[i]*R.b;
  end for;
  M -:= Transpose(M);  
  return M;
end function;

// The inverse of the above, converting a 9 by 9 alternating matrix of
// linear forms back to trivector

function Trivector(A)
  R := BaseRing(A);
  coeffs := [MC(A[i[1],i[2]],R.i[3]): i in ii3];
  mons := [R.i*R.j*R.k : i,j,k in [1..9] | i lt j and j lt k];
  return &+[coeffs[i]*mons[i] : i in [1..#mons]];
end function;

// The (right) action of Gm x GL_9 on the space of trivectors

function Apply(phi,tr)
  la,T := Explode(tr);
  A := AlternatingMatrix(phi);
  A1 := la*Transpose(T)*Matrix(9,9,[A[i,j]^T:i,j in [1..9]])*T;
  return Trivector(A1);
end function;

// The Coble cubic associated to a trivector (as defined before
// Theorem 2.6).

function CobleCubic(phi)
  R := Parent(phi);
  A := AlternatingMatrix(phi);
  return ExactQuotient(Pfaffians(A,8)[1],R.9);
end function;

print "Section 1 : Introduction";

// The non-trivial element of III[3] recorded in the introduction.
// (Taken from Example 18.3)

R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(QQ,9);
P8 := Proj(R);

psi := v1*v2*v9 + v1*v3*v6 - v1*v4*v5 + v2*v3*v7 + v2*v3*v8 + v2*v4*v7
  - v2*v8*v9 - v3*v5*v8 + v4*v5*v7 + v4*v5*v9 + v4*v6*v8 - v5*v6*v8
  - v5*v7*v9 + v6*v7*v9 + v6*v8*v9 - v7*v8*v9;

F := CobleCubic(psi);

assert F eq v1^2*v9 - v1*v2*v5 - v1*v2*v6 - v1*v3*v7 - v1*v3*v8
  - v1*v4*v7 + v1*v5*v6 - v1*v7*v9 - v1*v9^2 - v2^2*v8 - v2*v3*v4
  + v2*v3*v9 - v2*v4*v9 + v2*v5*v7 + v2*v5*v9 - v2*v6*v8 - v3^2*v5
  - v3*v4*v5 - v3*v4*v6 + v3*v5*v6 + v3*v7^2 + 2*v3*v7*v8 + v3*v7*v9
  + v3*v8*v9 - v4^2*v6 + v4*v5*v6 - v4*v6*v9 + v4*v7*v8 + v4*v8^2
  + v5^2*v7 + v5^2*v8 - v5*v7*v8 - v5*v8^2 + v5*v9^2 - v6^2*v7
  - v6*v7*v8 + v6*v9^2 - v8^2*v9;

XX := Scheme(P8,[Derivative(F,i): i in [1..9]]);
assert [ Dimension(XX), Degree(XX) ] eq [ 2, 18 ];
assert {* Degree(f) : f in MinimalBasis(XX) *} eq {* 2^^9, 3^^3 *};

print "Section 2 : Statement of results";

// An example of a singular trivector that defines a surface whose
// reduced subscheme is smooth. This might be considered analogous
// to the singular plane cubic x^3 = 0. 

P8<v1,v2,v3,v4,v5,v6,v7,v8,v9> := ProjectiveSpace(QQ,8);
M := Matrix(3,3,[[v1,v2,v1],[v2,v3,0],[v1,0,-v2-v3]]);
assert Transpose(M) eq M;
phi := v1*v2*v3 + &+[M[i,j]*P8.(i+3)*P8.(j+6): i,j in [1..3]];
A := AlternatingMatrix(phi);
X := Scheme(P8,Pfaffians(A,6));
Xred := ReducedSubscheme(X);
P1P2<s,t,x,y,z> := ProductProjectiveSpace(QQ,[1,2]);
MM := Matrix(3,3,[&+[MC(M[i,j],P8.k)*P1P2.(j+2) : j in [1..3]]: i,k in [1..3]]);
Sigma := Scheme(P1P2,Determinant(MM));
P5<z1,z2,z3,z4,z5,z6> := ProjectiveSpace(QQ,5);
ss := map<Sigma->P5|[s*x,s*y,s*z,t*x,t*y,t*z]>;
tt := map<P5->P8|[0,0,0,z1,z2,z3,z4,z5,z6]>;
assert Xred eq Image(ss*tt);
assert not IsSingular(Xred);
assert Dimension(TangentSpace(X![0,0,0,0,0,0,0,0,1])) eq 3;

// The normal forms as recorded in Theorem 2.13

function NormalForm(R,h,f1,f2)
  P<x> := Universe([h,f1,f2]);
  v1,v2,v3,v4,v5,v6,v7,v8,v9 := Explode([R.i : i in [1..9]]);
  a5,a3,a1 := Explode([Coefficient(h,i): i in [0..2]]);
  assert h eq a1*x^2 + a3*x + a5;
  d := Degree(f1);
  case d :
  when 0 :
    a10,a8,a6,a4,a2 := Explode([Coefficient(f2,i): i in [0..4]]);
    assert f1 eq 1;
    assert f2 eq x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
    phi := -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 - v2*v6*v8 - a4*v2*v7*v9
      + a2*v2*v8*v9 - v3*v5*v8 - v3*v6*v9 + a8*v3*v7*v8 - a6*v3*v7*v9
      - v4*v5*v9 + a10*v4*v7*v8 - a5*v5*v7*v8 + a3*v5*v7*v9 - a1*v5*v8*v9;
  when 1 :
    bb2 := Coefficient(f1,0);
    cc8,cc6,cc4,cc2 := Explode([Coefficient(f2,i): i in [0..3]]);
    assert h eq a1*x^2 + a3*x + a5;
    assert f1 eq x + bb2;
    assert f2 eq x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
    phi := -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 + a3*v2*v7*v8 - a5*v2*v7*v9
      + bb2*v2*v8*v9 - v3*v5*v8 + cc8*v3*v7*v9 - v4*v5*v9 - v4*v6*v8
      - cc4*v4*v7*v8 + cc6*v4*v7*v9 - v5*v6*v9 - cc2*v5*v7*v8 + a1*v5*v8*v9;
  when 2 :
    bb4,bb2 := Explode([Coefficient(f1,i) : i in [0..1]]);
    cc6,cc4,cc2 := Explode([Coefficient(f2,i): i in [0..2]]);
    assert h eq a1*x^2 + a3*x + a5;
    assert f1 eq x^2 + bb2*x + bb4;
    assert f2 eq x^3 + cc2*x^2 + cc4*x + cc6;
    phi := -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 - v2*v6*v8 - cc4*v2*v7*v9
      + cc2*v2*v8*v9 - v3*v5*v8 - a5*v3*v7*v8 - cc6*v3*v7*v9 - v4*v5*v9
      - bb4*v4*v7*v8 - v5*v6*v9 - bb2*v5*v7*v8 + a3*v5*v7*v9 - a1*v5*v8*v9;
  end case;
  return phi;
end function;

print "Section 3 : First steps";

// The example in the proof of Theorem 2.5

RR<x,y,z> := PolynomialRing(QQ,[1,1,2]);
P2 := Proj(RR);
phi := v1*v4*v9 + v1*v6*v8 + v2*v3*v9 + v2*v5*v8 + v2*v6*v7 + v3*v4*v8
  + v3*v5*v7 + v4*v5*v6;
A := AlternatingMatrix(phi);
X := Scheme(P8,Pfaffians(A,6));
aa := [ x^6, x^5*y, x^4*y^2, x^4*z, x^2*y^4 + x^3*y*z, x^2*y^2*z,
  y^6 + 3*x*y^3*z + x^2*z^2, y^4*z + 2*x*y*z^2, -z^3 ];
alpha := map<P2->X|aa>;
assert Image(alpha) eq X;
beta := map<X->P2|[v1,v2,v1*v4]>;
assert alpha*beta eq IdentityMap(P2);
assert beta*alpha eq IdentityMap(X);
Y := Scheme(P8,[ v1, v2, v3, v4, v5, v6, v7^2*v9 + v8^3 ]);
assert ReducedSubscheme(Scheme(X,v1)) eq Y;
assert forall{[i,j] : i,j in [7..9] | A[i,j] eq 0};

// Some details of the proof of Lemma 3.6

K<a345,a346,a347,a348,a349,a356,a357,a358,a359,a367,a368,a369,a378,a379,a389,
  a456,a457,a458,a459,a467,a468,a469,a478,a479,a489,
  a567,a568,a569,a578,a579,a589,
  a678,a679,a689,
  a789> := FunctionField(QQ,35);
R0<la,mu> := PolynomialRing(K,2);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(R0,9);
vv := [R.i*R.j*R.k : i,j,k in [3..9] | i lt j and j lt k];
phi := v1*v2*v3 + v1*v4*v5 + v2*v4*v6 + &+[K.i*vv[i] : i in [1..35]];
A := AlternatingMatrix(phi);
PiR := ChangeRing(KernelMatrix(Evaluate(A,[la,mu,0,0,0,0,0,0,0])),R);
forms0 := Eltseq(PiR*A*Transpose(PiR));
forms := [ la*A[6,7] - mu*A[5,7], la*A[6,8] - mu*A[5,8], la*A[6,9] - mu*A[5,9],
  A[7,8], A[7,9], A[8,9] ];
assert {a*f : a in [-1..1],f in forms} eq {a*f : a in [-1..1],f in forms0};
mat := Matrix(6,7,[MC(f,R.j): j in [3..9],f in forms]);
vec := Vector(7,[0,0,
  mu*a789, -la*a789, la*a689 - mu*a589, -la*a679 + mu*a579, la*a678 - mu*a578]);
assert vec*Transpose(mat) eq 0;

// Some details of the proof of Lemma 3.7

function SpecialAlternatingMatrix(vv,AA)
  v2,v3,v4,v5 := Explode(vv);
  A67,A68,A69,A78,A79,A89 := Explode(AA);
  return Matrix(9,9,[
    [ 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
    [ 0, 0, 0, v5, -v4, 0, 0, 0, 0 ],
    [ 0, 0, 0, 0, 0, -v4, -v5, 0, 0 ],
    [ 0, -v5, 0, 0, v2, v3, 0, 0, 0 ],
    [ 0, v4, 0, -v2, 0, 0, v3, 0, 0 ],
    [ 0, 0, v4, -v3, 0, 0, A67, A68, A69 ],
    [ 0, 0, v5, 0, -v3, -A67,  0, A78, A79 ], 
    [ 0, 0, 0, 0, 0, -A68, -A78, 0, A89 ],
    [ 0, 0, 0, 0, 0, -A69, -A79, -A89, 0 ]]);
end function;

K<a167,a267,a367,a168,a268,a368,a169,
  a269,a369,a178,a278,a378,a179,a279,
  a379,a189,a289,a389,a456,a457,a458,
  a459,a467,a468,a469,a478,a479,a489,a567,a568,a569,
  a578,a579,a589,a678,a679,a689,a789> := FunctionField(QQ,38);

R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);

q1prime := a167*v6*v7 + a168*v6*v8 + a169*v6*v9 + a178*v7*v8
  + a179*v7*v9 + a189*v8*v9;
q2prime := a267*v6*v7 + a268*v6*v8 + a269*v6*v9 + a278*v7*v8
  + a279*v7*v9 + a289*v8*v9;
q3prime := a367*v6*v7 + a368*v6*v8 + a369*v6*v9 + a378*v7*v8
  + a379*v7*v9 + a389*v8*v9;

// By a substitution v2 <- v2 + a v6 + b v7 + c v8 + d v9
// we may suppose that phi has no terms v4^v5^vk for k = 6,7,8,9.

r := // a456*v4*v5*v6 + a457*v4*v5*v7 + a458*v4*v5*v8 + a459*v4*v5*v9
   + a467*v4*v6*v7 + a468*v4*v6*v8 + a469*v4*v6*v9 + a478*v4*v7*v8
   + a479*v4*v7*v9 + a489*v4*v8*v9 + a567*v5*v6*v7 + a568*v5*v6*v8
   + a569*v5*v6*v9 + a578*v5*v7*v8 + a579*v5*v7*v9 + a589*v5*v8*v9
   + a678*v6*v7*v8 + a679*v6*v7*v9 + a689*v6*v8*v9 + a789*v7*v8*v9;

q1 := q1prime;
q2 := v4*v5 + q2prime;
q3 := v4*v6 + v5*v7 + q3prime;

phi := v1*q1 + v2*q2 + v3*q3 + r;

A := Evaluate(AlternatingMatrix(phi),[v1,v2,v3,v4,v5,0,0,0,0]);

A67 := a167*v1 + a267*v2 + a367*v3 + a467*v4 + a567*v5;
A68 := a168*v1 + a268*v2 + a368*v3 + a468*v4 + a568*v5;
A69 := a169*v1 + a269*v2 + a369*v3 + a469*v4 + a569*v5;
A78 := a178*v1 + a278*v2 + a378*v3 + a478*v4 + a578*v5;
A79 := a179*v1 + a279*v2 + a379*v3 + a479*v4 + a579*v5;
A89 := a189*v1 + a289*v2 + a389*v3 + a489*v4 + a589*v5;

AA := [A67,A68,A69,A78,A79,A89];
assert A eq SpecialAlternatingMatrix([v2,v3,v4,v5],AA);

// Checking Gamma' is contained in X = X_phi

R<v1,v2,v3,A67,a,b,p,q,r> :=  FunctionField(K,9);
vv := [v2,v3,a*p,b*p];
AA := [A67,a*q,a*r,b*q,b*r,0];
A := SpecialAlternatingMatrix(vv,AA);
assert Rank(A) eq 4; 
T := IdentityMatrix(R,9) + Matrix(R,9,9,[<4,5,b/a>,<7,6,-b/a>]);
A1 := T*A*Transpose(T);
assert forall{[i,j] : i,j in [1,2,3,4,7,8,9] | A1[i,j] eq 0};

print "Section 4 : The normal forms algorithm";

// The trivector in Lemma 4.1

function StandardTrivector(R,M,ll)
  v1,v2,v3,v4,v5,v6,v7,v8,v9 := Explode([R.i : i in [1..9]]);
  l7,l8,l9 := Explode(ll);
  phi := v2*v3*v4 - v5*(M[1,1]*v7 + M[1,2]*v8 + M[1,3]*v9)
                  - v6*(M[2,1]*v7 + M[2,2]*v8 + M[2,3]*v9)
		  + l7*v8*v9 - l8*v7*v9 + l9*v7*v8;
  return phi;
end function;

// Checking the normal forms in Theorems 2.13 and 4.2 are the same.
// (At the same time we also check Lemma 7.3.)

// Case d = 0

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,P!1,f);
M := Matrix(2,3,[v2,v3,v4,v1,v2,v3]);
l7 := v1 + a2*v2 - a1*v5;
l8 := a4*v2 + a6*v3 - a3*v5;
l9 := a8*v3 + a10*v4 - a5*v5;
assert StandardTrivector(R,M,[l7,l8,l9]) eq phi;
assert Derivative(CobleCubic(phi),v1) eq v2*v7 + v3*v8 + v4*v9;

// Case d = 1

K<a1,a3,a5,bb2,cc2,cc4,cc6,cc8> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x + bb2;
f2 := x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
M := Matrix(2,3,[v2,v3,v4,v1,v4,v5]);
l7 := v1 + bb2*v2 + a1*v5;
l8 := a5*v2 - cc8*v3 - cc6*v4;
l9 := a3*v2 - cc4*v4 - cc2*v5;
assert StandardTrivector(R,M,[l7,l8,l9]) eq phi;
assert Derivative(CobleCubic(phi),v1) eq v2*v7 + v3*v8 + v4*v9;

// Case d = 2

K<a1,a3,a5,bb2,bb4,cc2,cc4,cc6> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x^2 + bb2*x + bb4;
f2 := x^3 + cc2*x^2 + cc4*x + cc6;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
M := Matrix(2,3,[v2,v3,v4,v1,v2,v5]);
l7 := v1 + cc2*v2 - a1*v5;
l8 := cc4*v2 + cc6*v3 - a3*v5;
l9 := -a5*v3 - bb4*v4 - bb2*v5;
assert StandardTrivector(R,M,[l7,l8,l9]) eq phi;
assert Derivative(CobleCubic(phi),v1) eq v2*v7 + v3*v8 + v4*v9;

// Recovering the polynomials h,f1,f2 from a trivector in normal form

function Genus2CurveFromNormalForm(d,ll,x)
  R := Universe(ll);
  v1,v2,v3,v4,v5,v6,v7,v8,v9 := Explode([R.i : i in [1..9]]);
  assert d in [0,1,2];
  l7,l8,l9 := Explode(ll);
  case d :
  when 0 :
    a1 := -MC(l7,v5); a2 := MC(l7,v2); a3 := -MC(l8,v5); a4 := MC(l8,v2);
    a5 := -MC(l9,v5); a6 := MC(l8,v3); a8 := MC(l9,v3); a10 := MC(l9,v4);
    h := a1*x^2 + a3*x + a5;
    f1 := Parent(x)!1;
    f2 := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
  when 1:
    a1 := MC(l7,v5); a3 := MC(l9,v2); a5 := MC(l8,v2); bb2 := MC(l7,v2);
    cc2 := -MC(l9,v5); cc4 := -MC(l9,v4); cc6 := -MC(l8,v4); cc8 := -MC(l8,v3);
    h := a1*x^2 + a3*x + a5;
    f1 := x + bb2;
    f2 := x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
  when 2:
    a1 := -MC(l7,v5); a3 := -MC(l8,v5); a5 := -MC(l9,v3); bb2 := -MC(l9,v5);
    bb4 := -MC(l9,v4); cc2 := MC(l7,v2); cc4 := MC(l8,v2); cc6 := MC(l8,v3);
    h := a1*x^2 + a3*x + a5;
    f1 := x^2 + bb2*x + bb4;
    f2 := x^3 + cc2*x^2 + cc4*x + cc6;
  end case;
  return h,f1,f2;
end function;

// The normal forms algorithm (= Theorem 4.2)

function ToNormalForm(phi,pt)

  phi0 := phi; // keeping a copy of the original trivector
  
  R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := Parent(phi);
  k := BaseRing(R);
  P<x> := PolynomialRing(k);

// Following the proof of Lemma 3.5.

// We move the given point to [1,0,0,0,0,0,0,0,0]

  M := Matrix(1,9,Eltseq(pt));
  _,_,T := SmithForm(M);
  T := ChangeRing(T,k);
  tr := <1,Transpose(T)^(-1)>;
  phi := Apply(phi,tr);
  
// We write phi = v1^q + r where q in wedge^2 <v6,v7,v8,v9>.

  A := AlternatingMatrix(phi);
  A1 := Evaluate(A,[1,0,0,0,0,0,0,0,0]);
  A1 := Matrix(8,8,[A1[i,j] : i,j in [2..9]]);
  _,T := SmithForm(A1);
  T := Transpose(T)*Matrix(k,8,8,[<i,9-i,1> : i in [1..8]]);
  T := DiagonalJoin(Id(k,1),T);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// We arrange that only the last of [345],[245],[235],[234] appears.

  cc := [MC(phi,m): m in [v3*v4*v5,v2*v4*v5,v2*v3*v5,v2*v3*v4]];
  M := Matrix(k,1,4,[(-1)^i*cc[i] : i in [1..4]]);
  _,_,T := SmithForm(M);
  T := Transpose(T)^(-1);
  T := T*Matrix(k,4,4,[<i,5-i,1> : i in [1..4]]);
  T := DiagonalJoin(<Id(k,1),T,Id(k,4)>);
  phi := Apply(phi,<1,T>); tr[2] *:= T;
  
// We eliminate all terms of degree 2 in v2,v3,v4

  function Tidy1(phi,tr)
    c := MC(phi,v2*v3*v4);
    error if c eq 0, "The given point is singular";
    A := AlternatingMatrix(phi);
    ff := [A[3,4],A[4,2],A[2,3]];
    T := Id(k,9);
    T -:= Matrix(k,9,9,[<i+1,j,MC(ff[i],R.j)/c>: j in [6..9],i in [1..3]]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;
    return phi,tr;
  end function;
  phi,tr := Tidy1(phi,tr);

// We arrange that l7,l8,l9 have no terms v6,v7,v8,v9

  function Tidy2(phi,tr)
    A := AlternatingMatrix(phi);
    mat := Evaluate(A,[1,0,0,0,0,0,0,0,0]);
    mat := Matrix(4,4,[mat[i,j]: i,j in [6..9]]);
    aa := [MC(phi,m): m in [v7*v8*v9,v6*v8*v9,v6*v7*v9,v6*v7*v8]];
    aa := (1/Pfaffian(mat))*Vector([(-1)^j*aa[j] : j in [1..4]])*mat;
    T := Id(k,9) + Matrix(k,9,9,[<1,j+5,aa[j]> : j in [1..4]]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;
    return phi,tr;
  end function;
  phi,tr := Tidy2(phi,tr);

// Following the proof of Lemma 4.1

// We have A[2,5],A[3,5],A[4,5] in <v6,v7,v8,v9>. We arrange
// that they span <v7,v8,v9>

  A := AlternatingMatrix(phi);
  M := Matrix(3,4,[MC(A[i,5],R.j) : j in [6..9],i in [2..4]]);
  _,_,T := SmithForm(M);
  T := T*Matrix(k,4,4,[<i,5-i,1> : i in [1..4]]);
  T := DiagonalJoin(Id(k,5),T);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// Following the proof of Theorem 4.2

// We carry out column operations so that M[2,1] involves v1, but
// M[2,2] and M[2,3] do not.

  A := AlternatingMatrix(phi);
  B := Matrix(k,1,3,[MC(A[6,j],R.1): j in [7..9]]);
  _,_,T := SmithForm(B);
  T := DiagonalJoin(Id(k,6),T);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// We make substitutions for v2,v3,v4, so that the first row of M
// is [v2 v3 v4].

  B := Matrix(k,3,3,[MC(phi,R.j*R.5*R.k): j in [2..4],k in [7..9]]);
  T := DiagonalJoin(<Id(k,1),-B^(-1),Id(k,5)>);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// The case where M[2,2] and M[2,3] do not involve v5.

  if MC(phi,v5*v6*v8) eq 0 and MC(phi,v5*v6*v9) eq 0 then
  
    d := 0;

// We arrange that M[2,3] does not involve v2.

    if MC(phi,v2*v6*v8) eq 0 then 
      T2 := Matrix(k,2,2,[0,1,1,0]);
      T := DiagonalJoin(<Id(k,2),T2,Id(k,3),T2>);
      phi := Apply(phi,<1,T>); tr[2] *:= T;
    end if;
    c := MC(phi,v2*v6*v9)/MC(phi,v2*v6*v8);
    T := Id(k,9) + Matrix(k,9,9,[<4,3,c>,<8,9,-c>]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

// We make a substitution for v3

    cc := [-MC(phi,R.i*v6*v9): i in [3..4]];
    N := Matrix(3,3,[1,0,0,0,cc[1],0,0,cc[2],1]);
    T := DiagonalJoin(<Id(k,1),Transpose(N)^(-1),Id(k,2),N>);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

// We make a substitution for v2

    bb := [-MC(phi,R.i*v6*v8): i in [2..4]];
    N := Matrix(3,3,[bb[1],0,0,bb[2],1,0,bb[3],0,1]);
    T := DiagonalJoin(<Id(k,1),Transpose(N)^(-1),Id(k,2),N>);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

// We make a substitution for v1

    aa := [-MC(phi,R.i*v6*v7): i in [1..5]];
    T := Id(k,9);
    T[1] := (1/aa[1])*Vector(k,9,[1,-aa[2],-aa[3],-aa[4],-aa[5],0,0,0,0]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

  else

// We arrange that M[2,2] does not involve v5.

    if MC(phi,v5*v6*v9) eq 0 then 
      T2 := Matrix(k,2,2,[0,1,1,0]);
      T := DiagonalJoin(<Id(k,2),T2,Id(k,3),T2>);
      phi := Apply(phi,<1,T>); tr[2] *:= T;
    end if;
    c := MC(phi,v5*v6*v8)/MC(phi,v5*v6*v9);
    T := Id(k,9) + Matrix(k,9,9,[<3,4,c>,<9,8,-c>]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

// We perform a row operation so that M[2,2] also does not involve v3.

    c := MC(phi,v3*v6*v8);
    T := Id(k,9) + Matrix(k,9,9,[<5,6,c>]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;
 
// We make a substitution for v5 so that M[2,3] = v5.

    c := -MC(phi,v5*v6*v9);
    T := Id(k,9) + Matrix(k,9,9,[<5,j,MC(phi,R.j*v6*v9)/c> : j in [2..4]]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;
    T := DiagonalMatrix(k,[1,c,c,c,1/c,1,1,1,1]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;
    
// Revisiting the end of the proof of Lemma 3.5

    phi,tr := Tidy1(phi,tr);
    phi,tr := Tidy2(phi,tr);

// The case where M[2,2] does not involve v2.

    if MC(phi,v2*v6*v8) eq 0 then

      d := 1;

// We arrange that M[2,2] = v4

      b := -MC(phi,v4*v6*v8);
      T := DiagonalMatrix(k,[1,1,b,1,1,1,1,1/b,1]);
      phi := Apply(phi,<1,T>); tr[2] *:= T;

    else
 
      d := 2;

// We make a substitution for v2

      bb := [-MC(phi,R.i*v6*v8): i in [2..4]];
      assert bb[2] eq 0;
      N := Matrix(3,3,[bb[1],0,0,bb[2],1,0,bb[3],0,1]);
      T := DiagonalJoin(<Id(k,1),Transpose(N)^(-1),Id(k,2),N>);
      phi := Apply(phi,<1,T>); tr[2] *:= T;

    end if;

// We make a substitution for v1 so that M[2,1] = v1.

    aa := [-MC(phi,R.i*v6*v7): i in [1..5]];
    T := Id(k,9);
    T[1] := (1/aa[1])*Vector(k,9,[1,-aa[2],-aa[3],-aa[4],-aa[5],0,0,0,0]);
    phi := Apply(phi,<1,T>); tr[2] *:= T;

  end if;

// Some scaling so that l7 = c*x1 + ... with c = 1

  c := MC(phi,v1*v8*v9);
  T := DiagonalMatrix(k,9,[1,1,1,1,1,1,1/c,1/c,1/c]);
  phi := Apply(phi,<c,T>); tr := <tr[1]*c,tr[2]*T>;

// A substitution for v6 so that l8 and l9 do not involve v1

  c1 := MC(phi,v1*v7*v8);
  c2 := MC(phi,v1*v7*v9);
  T := Id(k,9) + Matrix(k,9,9,[<6,8,-c1>,<6,9,-c2>]);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// Some scaling so that [234] has coefficient 1

  la := MC(phi,v2*v3*v4);
  if d eq 0 then
    tr1 := <1/la,DiagonalMatrix(k,9,[la^2,la,1,1/la,la^2,la,1/la^2,1/la,1])>;
  else
    tr1 := <1,DiagonalMatrix(k,[la,1,1/la,1,la,1,1/la,1,1/la])>;
  end if;
  phi := Apply(phi,tr1); tr := <tr[i]*tr1[i]: i in [1,2]>;

// We arrange that l7 has no terms v3, v4, and (when d = 0,2) l8 has
// no term v4, and (when d = 1) l9 has no term v3

  aa := [MC(phi,m): m in [v4*v7*v9,v4*v8*v9,v3*v8*v9]];
  if d eq 1 then aa[1] := MC(phi,v3*v7*v8); end if;
  aa := [[1,1,-1][j]*aa[j] : j in [1..3]];
  T := Id(k,9) + Matrix(k,9,9,[<5,j+6,aa[j]> : j in [1..3]]);
  phi := Apply(phi,<1,T>); tr[2] *:= T;
  phi,tr := Tidy2(phi,tr);

// We arrange that (when d = 0,2) l9 has no term v2, and (when d = 1)
// l8 has no term v5.

  c := MC(phi,v2*v7*v8);
  if d eq 1 then c := MC(phi,v5*v7*v9); end if;
  T := Id(k,9) + Matrix(k,9,9,[<6,7,c>]);
  phi := Apply(phi,<1,T>); tr[2] *:= T;

// The trivector is now in one of the three normal forms

  A := AlternatingMatrix(phi);
  ll := [A[8,9],A[9,7],A[7,8]];
  h,f1,f2 := Genus2CurveFromNormalForm(d,ll,P.1);
  assert phi eq NormalForm(R,h,f1,f2);
  assert phi eq Apply(phi0,tr);
  
  return phi,h,f1,f2,tr;
end function;

// Some ramdomly chosen trivectors (not mentioned in the paper)
// that we use to test our normal forms algorithm

R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(QQ,9);
test_data := [
<11, 2*v1*v2*v3 + 2*v1*v2*v4 + 3*v1*v2*v7 + 10*v1*v2*v8 + 5*v1*v2*v9 + 
    5*v1*v3*v4 + 3*v1*v3*v5 + 9*v1*v3*v6 + 6*v1*v3*v7 + 2*v1*v3*v8 + 4*v1*v3*v9 
    + 3*v1*v4*v5 + 4*v1*v4*v6 + 4*v1*v4*v7 + 10*v1*v4*v8 + 5*v1*v4*v9 + 
    8*v1*v5*v6 + 3*v1*v5*v7 + 9*v1*v5*v8 + 7*v1*v5*v9 + 6*v1*v6*v7 + 2*v1*v6*v8 
    + 9*v1*v6*v9 + 5*v1*v7*v8 + 3*v1*v7*v9 + 5*v1*v8*v9 + 4*v2*v3*v4 + 
    8*v2*v3*v5 + 4*v2*v3*v6 + 10*v2*v3*v7 + 7*v2*v3*v8 + 5*v2*v3*v9 + v2*v4*v5 +
    5*v2*v4*v6 + 7*v2*v4*v7 + 7*v2*v4*v8 + 2*v2*v4*v9 + 10*v2*v5*v6 + 3*v2*v5*v8
    + 2*v2*v5*v9 + 10*v2*v6*v8 + 7*v2*v6*v9 + 4*v2*v7*v8 + 8*v2*v7*v9 + 
    4*v2*v8*v9 + 9*v3*v4*v5 + 9*v3*v4*v6 + 10*v3*v4*v7 + v3*v4*v8 + 8*v3*v4*v9 +
    5*v3*v5*v6 + 6*v3*v5*v7 + 2*v3*v6*v7 + v3*v6*v8 + 2*v3*v6*v9 + 7*v3*v7*v8 + 
    7*v3*v7*v9 + 2*v3*v8*v9 + 10*v4*v5*v6 + 10*v4*v5*v7 + 6*v4*v5*v8 + 
    8*v4*v5*v9 + 4*v4*v6*v7 + 6*v4*v6*v8 + 7*v4*v6*v9 + 4*v4*v7*v8 + 7*v4*v7*v9 
    + 7*v4*v8*v9 + v5*v6*v7 + 6*v5*v6*v8 + 3*v5*v6*v9 + 5*v5*v7*v8 + 2*v5*v7*v9 
    + 4*v5*v8*v9 + 4*v6*v7*v8 + 3*v6*v7*v9 + 8*v6*v8*v9 + 3*v7*v8*v9,
    [ 0, 10, 0, 6, 1, 0, 0, 5 ],
    [[ 7, 1, 2, 9, 10, 10, 10, 3, 1 ],
    [ 3, 8, 6, 9, 4, 4, 0, 2, 1 ],
    [ 5, 10, 6, 10, 6, 4, 0, 10, 1 ]
]>,
<13, 6*v1*v2*v3 + 7*v1*v2*v5 + 3*v1*v2*v6 + 12*v1*v2*v7 + 4*v1*v2*v8 + 
    11*v1*v2*v9 + v1*v3*v4 + 2*v1*v3*v5 + 4*v1*v3*v6 + 5*v1*v3*v7 + 2*v1*v3*v8 +
    4*v1*v3*v9 + 12*v1*v4*v5 + v1*v4*v6 + 7*v1*v4*v7 + 6*v1*v4*v8 + 9*v1*v5*v6 +
    6*v1*v5*v7 + 6*v1*v5*v8 + 5*v1*v5*v9 + 11*v1*v6*v7 + 7*v1*v6*v8 + 7*v1*v7*v8
    + v1*v7*v9 + 2*v1*v8*v9 + v2*v3*v4 + 5*v2*v3*v5 + 8*v2*v3*v6 + 2*v2*v3*v7 + 
    3*v2*v3*v8 + 7*v2*v3*v9 + v2*v4*v5 + 12*v2*v4*v6 + 5*v2*v4*v7 + 6*v2*v4*v9 +
    11*v2*v5*v6 + 10*v2*v5*v7 + 11*v2*v5*v8 + 11*v2*v5*v9 + 10*v2*v6*v7 + 
    10*v2*v6*v8 + 11*v2*v6*v9 + 10*v2*v7*v8 + 2*v2*v7*v9 + 4*v2*v8*v9 + 
    4*v3*v4*v5 + v3*v4*v6 + v3*v4*v7 + 2*v3*v4*v8 + 4*v3*v4*v9 + 2*v3*v5*v6 + 
    4*v3*v5*v7 + 12*v3*v5*v8 + 3*v3*v5*v9 + 8*v3*v6*v7 + 9*v3*v6*v8 + 
    12*v3*v6*v9 + 3*v3*v7*v8 + 10*v3*v7*v9 + 7*v3*v8*v9 + 9*v4*v5*v6 + 
    4*v4*v5*v8 + 8*v4*v5*v9 + 8*v4*v6*v7 + 4*v4*v6*v8 + 6*v4*v6*v9 + 12*v4*v7*v8
    + v4*v7*v9 + 10*v4*v8*v9 + 7*v5*v6*v7 + v5*v6*v8 + 11*v5*v6*v9 + 6*v5*v7*v8 
    + 9*v5*v7*v9 + 11*v6*v7*v8 + v6*v7*v9 + 9*v6*v8*v9 + 8*v7*v8*v9,
    [ 0, 11, 1, 5, 1, 4, 2, 11 ],
    [[ 7, 6, 5, 6, 12, 9, 8, 5, 1 ],
    [ 5, 3, 5, 4, 8, 7, 0, 9, 1 ],
    [ 6, 5, 6, 3, 11, 11, 0, 12, 1 ]
]>,
<17, 12*v1*v2*v3 + 7*v1*v2*v4 + 9*v1*v2*v5 + 9*v1*v2*v6 + 3*v1*v2*v7 + 
    13*v1*v2*v8 + 7*v1*v2*v9 + 3*v1*v3*v4 + 7*v1*v3*v5 + 3*v1*v3*v7 + 6*v1*v3*v8
    + 2*v1*v3*v9 + 13*v1*v4*v5 + 9*v1*v4*v6 + 13*v1*v4*v7 + 13*v1*v4*v8 + 
    11*v1*v4*v9 + 8*v1*v5*v6 + 15*v1*v5*v7 + 12*v1*v5*v8 + 11*v1*v5*v9 + 
    6*v1*v6*v7 + 6*v1*v6*v8 + 7*v1*v6*v9 + 10*v1*v7*v8 + 8*v1*v7*v9 + 
    16*v1*v8*v9 + 5*v2*v3*v4 + 14*v2*v3*v5 + 5*v2*v3*v6 + 11*v2*v3*v7 + 
    13*v2*v3*v8 + 14*v2*v3*v9 + 2*v2*v4*v6 + 10*v2*v4*v7 + 7*v2*v4*v8 + 
    3*v2*v4*v9 + v2*v5*v6 + 5*v2*v5*v8 + 7*v2*v5*v9 + 13*v2*v6*v7 + 4*v2*v6*v8 +
    13*v2*v6*v9 + 12*v2*v7*v8 + 14*v2*v7*v9 + 13*v2*v8*v9 + 3*v3*v4*v5 + 
    8*v3*v4*v6 + 15*v3*v4*v7 + 16*v3*v4*v8 + 6*v3*v4*v9 + 11*v3*v5*v6 + 
    11*v3*v5*v7 + 11*v3*v5*v8 + 10*v3*v5*v9 + 15*v3*v6*v7 + 5*v3*v6*v8 + 
    10*v3*v6*v9 + 10*v3*v7*v8 + 16*v3*v7*v9 + 9*v3*v8*v9 + 3*v4*v5*v6 + 
    13*v4*v5*v7 + 4*v4*v5*v8 + 16*v4*v5*v9 + v4*v6*v7 + v4*v6*v8 + 9*v4*v6*v9 + 
    2*v4*v7*v8 + 15*v4*v7*v9 + 5*v4*v8*v9 + 5*v5*v6*v7 + 6*v5*v6*v8 + 8*v5*v6*v9
    + 11*v5*v7*v8 + 4*v5*v7*v9 + 6*v5*v8*v9 + 16*v6*v7*v8 + 12*v6*v7*v9 + 
    9*v6*v8*v9 + 3*v7*v8*v9,
    [ 1, 15, 0, 7, 1, 4, 14, 6 ],
    [[ 7, 1, 13, 16, 1, 7, 0, 1, 1 ],
    [ 6, 12, 13, 1, 6, 6, 0, 8, 1 ],
    [ 16, 6, 10, 14, 7, 9, 0, 0, 1 ]
]>,
<19, v1*v2*v3 + 9*v1*v2*v4 + 13*v1*v2*v5 + 13*v1*v2*v6 + 13*v1*v2*v7 + 
    17*v1*v2*v8 + 4*v1*v2*v9 + 6*v1*v3*v4 + 14*v1*v3*v5 + 11*v1*v3*v6 + 
    8*v1*v3*v7 + 2*v1*v3*v8 + 7*v1*v3*v9 + 6*v1*v4*v5 + 11*v1*v4*v6 + 
    16*v1*v4*v7 + 13*v1*v4*v8 + 3*v1*v4*v9 + 2*v1*v5*v6 + 5*v1*v5*v7 + 
    18*v1*v5*v8 + v1*v5*v9 + 5*v1*v6*v7 + v1*v6*v8 + 13*v1*v6*v9 + v1*v7*v8 + 
    13*v1*v7*v9 + 6*v1*v8*v9 + 3*v2*v3*v4 + 12*v2*v3*v6 + 15*v2*v3*v7 + 
    4*v2*v3*v8 + v2*v3*v9 + 10*v2*v4*v5 + 7*v2*v4*v6 + 2*v2*v4*v7 + 7*v2*v4*v8 +
    8*v2*v4*v9 + 10*v2*v5*v6 + 4*v2*v5*v8 + 2*v2*v5*v9 + 7*v2*v6*v7 + 
    11*v2*v6*v8 + 9*v2*v6*v9 + 11*v2*v7*v8 + 18*v2*v7*v9 + 12*v2*v8*v9 + 
    18*v3*v4*v5 + 5*v3*v4*v6 + v3*v4*v7 + 7*v3*v4*v8 + 5*v3*v4*v9 + 17*v3*v5*v6 
    + 4*v3*v5*v7 + 3*v3*v5*v8 + v3*v5*v9 + 4*v3*v6*v7 + 17*v3*v6*v8 + 
    13*v3*v6*v9 + v3*v7*v8 + 14*v3*v7*v9 + 13*v3*v8*v9 + 4*v4*v5*v6 + 5*v4*v5*v7
    + 11*v4*v5*v8 + 5*v4*v5*v9 + 12*v4*v6*v7 + 9*v4*v6*v8 + 11*v4*v6*v9 + 
    17*v4*v7*v8 + 15*v4*v7*v9 + 11*v5*v6*v7 + 9*v5*v6*v8 + 2*v5*v6*v9 + 
    17*v5*v7*v8 + 18*v5*v7*v9 + 16*v5*v8*v9 + 3*v6*v7*v8 + 10*v6*v7*v9 + 
    16*v7*v8*v9,
    [ 0, 2, 1, 1, 1, 4, 6, 12 ],
    [[ 2, 14, 12, 8, 14, 1, 18, 15, 1 ],
    [ 0, 0, 13, 15, 11, 18, 16, 10, 1 ],
    [ 0, 0, 17, 15, 17, 1, 9, 5, 1 ]
]>
];

IndentPush();

print "Testing the normal forms algorithm";

for dd in test_data do
  p,phi,aa,pts := Explode(dd);
  printf "Example over GF(%o)\n",p;
  k := GF(p);
  R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(k,9);
  phi := R!phi;
  P<x> := PolynomialRing(k);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  h := a1*x^2 + a3*x + a5;
  f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
  C := HyperellipticCurve(f,h);
  for d in [0..2] do
    _,h,f1,f2 := ToNormalForm(R!phi,pts[d+1]);
    C1 := HyperellipticCurve(f1*f2,h);
    assert IsIsomorphic(C,C1);
    assert Degree(f1) eq d;
  end for;
end for;

IndentPop();

// Some details of the proof of Lemma 4.3

K<a1,a2,a3,a4,a5,b1,b2,b3,b4,b5,c1,c2,c3,c4,c5,
  d1,d2,d3,d4,d5,e1,e2,e3,e4,e5,f1,f2,f3,f4,f5> := FunctionField(QQ,30);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);

m21 := a1*v1 + a2*v2 + a3*v3 + a4*v4 + a5*v5;
m22 := b1*v1 + b2*v2 + b3*v3 + b4*v4 + b5*v5;
m23 := c1*v1 + c2*v2 + c3*v3 + c4*v4 + c5*v5;

l7 := d1*v1 + d2*v2 + d3*v3 + d4*v4 + d5*v5;
l8 := e1*v1 + e2*v2 + e3*v3 + e4*v4 + e5*v5;
l9 := f1*v1 + f2*v2 + f3*v3 + f4*v4 + f5*v5;

M := Matrix(R,2,3,[[v2,v3,v4],[m21,m22,m23]]);
phi := StandardTrivector(R,M,[l7,l8,l9]);
A := AlternatingMatrix(phi);
A := Evaluate(A,[v1,v2,v3,v4,v5,0,0,0,0]);

assert A eq Matrix(9,9,[
  [ 0,   0,   0,   0,   0,   0,   0,   0,   0 ],
  [ 0,   0,  v4, -v3,   0,   0,  v5,   0,   0 ],
  [ 0, -v4,   0,  v2,   0,   0,   0,  v5,   0 ],
  [ 0,  v3, -v2,   0,   0,   0,   0,   0,  v5 ],
  [ 0,   0,   0,   0,   0,   0, -v2, -v3, -v4 ],
  [ 0,   0,   0,   0,   0,   0,-m21,-m22,-m23 ],
  [ 0, -v5,   0,   0,  v2, m21,   0,  l9, -l8 ],
  [ 0,   0, -v5,   0,  v3, m22, -l9,   0,  l7 ],
  [ 0,   0,   0, -v5,  v4, m23,  l8, -l7,   0 ]]);

R<v2,v3,v4,v5,l7,l8,l9> := PolynomialRing(K,7);

// Deleting the 1st and 6th rows and columns of the matrix above.

A := Matrix(7,7,[
  [   0,  v4, -v3,   0,  v5,   0,   0 ],
  [ -v4,   0,  v2,   0,   0,  v5,   0 ],
  [  v3, -v2,   0,   0,   0,   0,  v5 ],
  [   0,   0,   0,   0, -v2, -v3, -v4 ],
  [ -v5,   0,   0,  v2,   0,  l9, -l8 ],
  [   0, -v5,   0,  v3, -l9,   0,  l7 ],
  [   0,   0, -v5,  v4,  l8, -l7,   0 ]]);

qq := v5^2 - v2*l7 - v3*l8 - v4*l9;
assert Pfaffians(A,6) eq [e*qq : e in [-v5,v4,0,v2,0,0,-v3]];

// Some details of the proof of Lemma 4.4

// Case  d = 0

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
R<v1,v2,v3,v4,v5> := PolynomialRing(K,5);
M := Matrix(2,3,[v2,v3,v4,v1,v2,v3]);
l7 := v1 + a2*v2 - a1*v5;
l8 := a4*v2 + a6*v3 - a3*v5;
l9 := a8*v3 + a10*v4 - a5*v5;
C := HyperellipticCurve(f,h);
KC<x,y> := FunctionField(C);
CC := Curve(Proj(R),Minors(M,2) cat [v5^2 - v2*l7 - v3*l8 - v4*l9]);
iota := map<C->CC|[x^3,x^2,x,1,y]>;
assert Image(iota) eq CC;

// Case d = 1

K<a1,a3,a5,bb2,cc2,cc4,cc6,cc8> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x + bb2;
f2 := x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
R<v1,v2,v3,v4,v5> := PolynomialRing(K,5);
M := Matrix(2,3,[v2,v3,v4,v1,v4,v5]);
l7 := v1 + bb2*v2 + a1*v5;
l8 := a5*v2 - cc8*v3 - cc6*v4;
l9 := a3*v2 - cc4*v4 - cc2*v5;
C := HyperellipticCurve(f1*f2,h);
KC<x,y> := FunctionField(C);
f1 := Evaluate(f1,x);
CC := Curve(Proj(R),Minors(M,2) cat [v5^2 - v2*l7 - v3*l8 - v4*l9]);
iota := map<C->CC|[x*y/f1,y/f1,1,x,x^2]>;
assert Image(iota) eq CC;

// Case d = 2

K<a1,a3,a5,bb2,bb4,cc2,cc4,cc6> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x^2 + bb2*x + bb4;
f2 := x^3 + cc2*x^2 + cc4*x + cc6;
R<v1,v2,v3,v4,v5> := PolynomialRing(K,5);
M := Matrix(2,3,[v2,v3,v4,v1,v2,v5]);
l7 := v1 + cc2*v2 - a1*v5;
l8 := cc4*v2 + cc6*v3 - a3*v5;
l9 := -a5*v3 - bb4*v4 - bb2*v5;
C := HyperellipticCurve(f1*f2,h);
KC<x,y> := FunctionField(C);
f1 := Evaluate(f1,x);
CC := Curve(Proj(R),Minors(M,2) cat [v5^2 - v2*l7 - v3*l8 - v4*l9]);
iota := map<C->CC|[x^2,x,1,y/f1,x*y/f1]>;
assert Image(iota) eq CC;

print "Section 6 : The group law";

function TangentLine(A,P,flag) 
  R9 := BaseRing(A);
  AP := Evaluate(A,Eltseq(P));
  PiP := KernelMatrix(AP);
  ff := ChangeRing(PiP,R9)*A*ChangeRing(Transpose(PiP),R9);
  mat := Matrix(9,10,[[MC(ff[i,j],R9.k): i,j in [1..5] | i lt j]: k in [1..9]]);
  if not flag then
    TP := KernelMatrix(mat);
    for i in [1..3] do
      L := Matrix(2,9,[Eltseq(P),Eltseq(TP[i])]);
      if Rank(L) eq 2 and L*AP ne 0 then
        return L;
      end if;
    end for;
  end if;
  return KernelMatrix(HorizontalJoin(mat,AP));
end function;

// The algorithm in Theorem 6.4

function ComputeThirdPoint(A,P,Q)
  R9 := BaseRing(A);
  form := &+[A[i,j]*P[i]*Q[j] : i,j in [1..9]];
  if form ne 0 then
    // print "case (i)";
    L := Matrix(2,9,[Eltseq(P),Eltseq(Q)]);
    M := KernelMatrix(HorizontalJoin([Evaluate(A,Eltseq(L[i])) : i in [1..2]]));
  elif P ne Q then
    // print "case (ii)";
    L := TangentLine(A,P,true);
    M := TangentLine(A,Q,true);
  else
    // print "case (iii)";
    L := TangentLine(A,P,false);
    M := KernelMatrix(HorizontalJoin([Evaluate(A,Eltseq(L[i])) : i in [1..2]]));
  end if;
  Sigma := VerticalJoin(L,M);
  assert Nrows(Sigma) eq 4;
  assert Rank(Sigma) eq 4;
  ff := ChangeRing(Sigma,R9)*A*ChangeRing(Transpose(Sigma),R9);
  mat := Matrix(9,6,[[MC(ff[i,j],R9.k): i,j in [1..4] | i lt j]: k in [1..9]]);
  Sigma1 := KernelMatrix(mat);
  assert Nrows(Sigma1) eq 7;
  ff := ChangeRing(Sigma1,R9)*A*ChangeRing(Transpose(Sigma1),R9);
  mat := Matrix(9,21,[[MC(ff[i,j],R9.k): i,j in [1..7] | i lt j]: k in [1..9]]); 
  Sigma2 := KernelMatrix(mat);
  assert Nrows(Sigma2) eq 1;
  return Parent(P)!Eltseq(Sigma2);
end function;

IndentPush();

print "Testing the group law algorithm";

pt_data := [
    [[ 10, 1, 7, 7, 9, 4, 7, 0, 1 ],
     [ 4, 0, 0, 0, 4, 7, 3, 6, 1 ],
     [ 1, 8, 6, 6, 6, 8, 9, 0, 1 ]],
    [[ 4, 6, 0, 3, 1, 5, 3, 3, 1 ],
     [ 5, 0, 6, 9, 0, 8, 8, 4, 1 ],
     [ 6, 5, 6, 3, 11, 11, 0, 12, 1 ]],
    [[ 1, 5, 7, 2, 2, 0, 2, 12, 1 ],
     [ 9, 4, 6, 5, 9, 5, 3, 12, 1 ],
     [ 4, 5, 5, 2, 1, 15, 7, 0, 1 ] ],
    [[ 1, 15, 17, 14, 2, 3, 16, 16, 1],
     [ 7, 9, 15, 13, 3, 3, 4, 5, 1 ],
     [ 11, 3, 7, 14, 13, 9, 0, 11, 1 ]]];

for ctr in [1..#test_data] do

  p,phi := Explode(test_data[ctr]);
  k := GF(p);
  printf "Example over GF(%o)\n",p;
  R9<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(k,9);
  A := AlternatingMatrix(R9!phi);
  X := Scheme(Proj(R9),Pfaffians(A,6));
  
  P0,P1,P2 := Explode([X!pt : pt in pt_data[ctr]]);
  dd := [[2,48],[12,12],[17,24],[3,101]][ctr];
  G := AbelianGroup(dd);

  function MyAdd(P,Q)
    R := ComputeThirdPoint(A,P,Q);
    return ComputeThirdPoint(A,P0,R);
  end function;

  function MyMult(i,P);
    if i eq 0 then return P0; end if;
    if i eq 1 then return P; end if;
    Q := MyMult(Floor(i/2),P);
    ans := MyAdd(Q,Q);
    if IsOdd(i) then ans := MyAdd(P,ans); end if;
    return ans;
  end function;

  function iso(g)
    g1,g2 := Explode(Eltseq(g));
    return MyAdd(MyMult(g1,P1),MyMult(g2,P2));
  end function;

  for ctr in [1..5] do
    a := Random(G);
    b := Random(G);
    assert MyAdd(iso(a),iso(b)) eq iso(a+b);
  end for;
  
end for;

IndentPop();

// Checking Remark 6.5. We may assume that phi is in normal form
// and P = (1:0:0:0:0:0:0:0:0).

// Case d = 0

K<a1,a2,a3,a4,a5,a6,a8,a10,r> := FunctionField(QQ,9);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,P!1,f);
A := AlternatingMatrix(phi);
L := Matrix(2,9,[[1,0,0,0,0,0,0,0,0],[0,0,0,0,-r,1,0,0,0]]);
M := Matrix(2,9,[[0,0,0,0,1,0,0,0,0],[r^3,r^2,r,1,0,0,0,0,0]]);
assert ChangeRing(L,R)*A*ChangeRing(Transpose(M),R) eq 0;
// Intersecting <L,M> for two different choices of r gives
// T_P X = { (*:0:0:0:*:*:0:0:0) }

// Case d = 1

K<a1,a3,a5,bb2,cc2,cc4,cc6,cc8,r> := FunctionField(QQ,9);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x + bb2;
f2 := x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
A := AlternatingMatrix(phi);
L := Matrix(2,9,[[1,0,0,0,0,0,0,0,0],[0,0,0,0,-r,1,0,0,0]]);
M := Matrix(2,9,[[r,1,0,0,0,0,0,0,0],[0,0,1,r,r^2,0,0,0,0]]);
assert ChangeRing(L,R)*A*ChangeRing(Transpose(M),R) eq 0;
// Intersecting <L,M> for two different choices of r gives
// PR = { (s:t:0:0:0:0:0:0:0) }

// Case d = 2

K<a1,a3,a5,bb2,bb4,cc2,cc4,cc6,r> := FunctionField(QQ,9);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x^2 + bb2*x + bb4;
f2 := x^3 + cc2*x^2 + cc4*x + cc6;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
A := AlternatingMatrix(phi);
L := Matrix(2,9,[[1,0,0,0,0,0,0,0,0],[0,0,0,0,-r,1,0,0,0]]);
M := Matrix(2,9,[[0,0,0,1,r,0,0,0,0],[r^2,r,1,0,0,0,0,0,0]]);
assert ChangeRing(L,R)*A*ChangeRing(Transpose(M),R) eq 0;
// Intersecting <L,M> for two different choices of r gives
// PR = { (s:0:0:t:0:t:0:0:0) }

print "Section 7 : Completion of proofs";

// Example 7.6

K<a1,a2,a3,a4,a6> := FunctionField(QQ,5);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);

phi := v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 + v2*v6*v8 + a2*v2*v8*v9
  + a3*v3*v4*v9 - v3*v5*v8 + v3*v6*v9 - a6*v3*v7*v9 + a4*v3*v8*v9 - v4*v5*v9
  - v4*v7*v9 - a1*v5*v8*v9;

psi := -v4*v7*v8 + v4*v6*v9 - v1*v2*v3 - v3*v5*v7 - v3*v6*v8 + a6*v3*v6*v9
  - a1*v1*v2*v9 - v2*v5*v6 + v2*v8*v9 - a2*v2*v7*v9 + a4*v2*v6*v9 - v1*v5*v9
  - v1*v7*v9 - a3*v5*v6*v9;

assert CobleCubic(phi) eq -CobleCubic(psi);

_,h,f1,f2 := ToNormalForm(phi,[1,0,0,0,0,0,0,0,0]);
P<x> := Universe([h,f1,f2]);
assert h eq a1*x^2 + a3*x;
assert f1*f2 eq x^5 + a2*x^4 + a4*x^3 + a6*x^2 + x;

_,h,f1,f2 := ToNormalForm(psi,[0,0,0,1,0,0,0,0,0]);
P<x> := Universe([h,f1,f2]);
assert h eq a3*x^2 + a1*x;
assert f1*f2 eq x^5 + a6*x^4 + a4*x^3 + a2*x^2 + x;

print "Section 8 : Weierstrass equations for odd genus 2 curves";

// Equation (8.2)

function bInvariants(aa)
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  b2 := a1^2 + 4*a2;
  b4 := a1*a3 + 2*a4;
  b6 := 2*a1*a5 + a3^2 + 4*a6;
  b8 := a3*a5 + 2*a8;
  b10 := a5^2 + 4*a10;
  return [b2,b4,b6,b8,b10];
end function;

// Equation (8.4)

function cInvariants_from_bInvariants(bb)
  b2,b4,b6,b8,b10 := Explode(bb);
  c4 := b2^2 - 20*b4;
  c6 := b2^3 - 30*b2*b4 + 100*b6;
  c8 := 3*b2^4 - 120*b2^2*b4 + 800*b2*b6 - 16000*b8;
  c10 := b2^5 - 50*b2^3*b4 + 500*b2^2*b6 - 20000*b2*b8 + 200000*b10;
  return [c4,c6,c8,c10];
end function;

cInvariants := func<aa|cInvariants_from_bInvariants(bInvariants(aa))>;

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
P<x,y> := PolynomialRing(K,2);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
Weqn := y^2 + h*y - f;

b2,b4,b6,b8,b10 := Explode(bInvariants(aa));
Weqn1 := y^2 - (4*x^5 + b2*x^4 + 2*b4*x^3 + b6*x^2 + 2*b8*x + b10);
assert Weqn1 eq 4*Evaluate(Weqn,[x,(y - h)/2]);

// Equation (8.3)

c4,c6,c8,c10 := Explode(cInvariants(aa));
hh := x^5 - 250*c4*x^3 + 2500*c6*x^2 - 3125*c8*x + 12500*c10;
Weqn2 := y^2 - hh;
assert Weqn2 eq 2^8*5^10*Evaluate(Weqn1,[(x-5*b2)/(2^2*5^2),y/(2^4*5^5)]);

// The invariants recorded in the proof of Lemma 11.3

assert cInvariants([0,0,0,a4,0,a6,a8,a10]) eq
  [ -40*a4, 400*a6, -32000*a8, 800000*a10 ];

// Equation (8.5)

function InvariantMatrix(invs);
  c4,c6,c8,c10 := Explode(invs);
  return Matrix(4,4,[
    [   c4,          3*c6,                  c8,                 c10 ],
    [ 3*c6,   6*c4^2 + c8,       8*c4*c6 + c10,               c4*c8 ],
    [   c8, 8*c4*c6 + c10,  -5*c4*c8 + 24*c6^2, -6*c4*c10 + 3*c6*c8 ],
    [  c10,         c4*c8, -6*c4*c10 + 3*c6*c8,      -8*c6*c10+c8^2 ]]);
end function;

function Discriminant_g2(invs)
  det := Determinant(InvariantMatrix(invs));
  return (1/(2^24*5^15))*det;
end function;

Delta := Discriminant_g2([c4,c6,c8,c10]);

// Checking that c4,c6,c8,c10,Delta are primitive integer coefficient
// polynomials on Z[a1,a2,a3,a4,a5,a6,a8,a10] and that Delta is
// irreducible.

invs := [c4,c6,c8,c10,Delta];
assert forall{f : f in invs | Denominator(f) eq 1};
invs := [PolynomialRing(Integers(),8)|Numerator(f): f in invs];
assert forall{f : f in invs | GCD(Coefficients(f)) eq 1};
assert forall{f : f in invs | IsIrreducible(f) };

// Remark 13.4

P<x> := PolynomialRing(K);
hh := Evaluate(hh,[x,0]);
assert Evaluate(Derivative(hh),-5*x)/5^5 eq x^4 - 6*c4*x^2 - 8*c6*x - c8;

// Proof of Lemma 8.1

F := Evaluate(h^2 + 4*f,[x,0]);
assert Delta eq (1/2^8)*Discriminant(F);

R<c4,c6,c8,c10> := PolynomialRing(Rationals(),4);

F12 := 6*c4;
F18 := -54*c6;
F24 := -108*(c8 - 3*c4^2)/25;
F30 := 324*(c10 - c4*c6)/25;
Phi24 := (25*F24 - 9*F12^2)/4;
Phi30 := (25*F30 - F12*F18)/6;

// The matrix in [Hunt, page 153] and [Maschke, page 339]

MM := Matrix(4,4,[
    [ Phi30, 2*Phi24^2, F18*Phi24, F12*Phi24 ],
    [ 2*Phi24, 27*F12*Phi30 - 11*F18*Phi24, 3*F12*Phi24 - 4*F18^2,
          3*Phi30 - 4*F12*F18 ],
    [ F18, 3*F12*Phi24 - 4*F18^2, 13*F12*F18 - 3*Phi30, 9*F12^2 - 2*Phi24 ],
    [ F12, 3*Phi30 - 4*F12*F18, 9*F12^2 - 2*Phi24, F18 ]]);

assert MM eq 6*P*InvariantMatrix([c4,c6,c8,c10])*Q
  where P is Matrix(4,4,[
    [ 0, 0, 0, 9 ],
    [ 0, 0, -9, 0 ],
    [ 0, -3, 0, 0 ],
    [ 1, 0, 0, 0 ]])
  where Q is Matrix(4,4,[
    [ 1, 216*c6, 54*c4, 0 ],
    [ 0, 0, 0, -3 ],
    [ 0, 0, 9, 0 ],
    [ 0, 27, 0, 0 ]]);

// Equation (8.6) : Changes of coordinates (for Weierstrass equations)

function ApplyW(aa,tr);
  r,s0,s1,s2,u := Explode(tr);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  aa1 := a1 + 2*s0;
  aa2 := a2 - s0*a1 + 5*r - s0^2;
  aa3 := a3 + 2*r*a1 + 2*s1;
  aa4 := a4 - s0*a3 + 4*r*a2 - (2*r*s0 + s1)*a1 + 10*r^2 - 2*s0*s1;
  aa5 := a5 + r*a3 + r^2*a1 + 2*s2;
  aa6 := a6 - s0*a5 + 3*r*a4 - (r*s0 + s1)*a3 + 6*r^2*a2
    - (r^2*s0 + 2*r*s1 + s2)*a1 + 10*r^3 - 2*s0*s2 - s1^2;
  aa8 := a8 + 2*r*a6 - s1*a5 + 3*r^2*a4 - (r*s1 + s2)*a3 + 4*r^3*a2
    - (r^2*s1 + 2*r*s2)*a1 + 5*r^4 - 2*s1*s2;
  aa10 := a10 + r*a8 + r^2*a6 - s2*a5 + r^3*a4 - r*s2*a3 + r^4*a2
    - r^2*s2*a1 + r^5 - s2^2;
  aaa := [aa1,aa2,aa3,aa4,aa5,aa6,aa8,aa10];
  return [(1/u)^[1,2,3,4,5,6,8,10][i]*aaa[i] : i in [1..8]];
end function;

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
KK<r,s0,s1,s2,u> := FunctionField(K,5);
P<x> := PolynomialRing(KK);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
PP<y> := PolynomialRing(P);
subst := [u^2*x + r,u^5*y + u^4*s0*x^2 + u^2*s1*x + s2];
Weqn := subst[2]^2 + Evaluate(h,subst[1])*subst[2] - Evaluate(f,subst[1]);
Weqn *:= 1/u^10;
h1 := Coefficient(Weqn,1);
f1 := -Coefficient(Weqn,0);
aa5,aa3,aa1 := Explode([Coefficient(h1,i): i in [0..2]]);
aa10,aa8,aa6,aa4,aa2 := Explode([Coefficient(f1,i): i in [0..4]]);
aaa := [aa1,aa2,aa3,aa4,aa5,aa6,aa8,aa10];
assert aaa eq ApplyW(aa,[r,s0,s1,s2,u]);

// Composing two changes of coordinates (for Weierstrass equations)

function ComposeW(tr1,tr2)
  r,s0,s1,s2,u := Explode(tr1);
  rr,ss0,ss1,ss2,uu := Explode(tr2);
  return [r + u^2*rr, s0 + u*ss0, s1 + 2*s0*u^2*rr + u^3*ss1,
    s2 + s1*u^2*rr + s0*u^4*rr^2 + u^5*ss2, u*uu];
end function;

// The inverse of a change of coordinates (for Weierstrass equations)

function InverseW(tr)
  r,s0,s1,s2,u := Explode(tr);
  return [-r/u^2,-s0/u,(-s1 + 2*r*s0)/u^3,(-s2 + r*s1 - r^2*s0)/u^5,1/u];
end function;

// Putting a Weierstrass equation into shorter form

function ShorterW(aa);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  tr := ComposeW([0,-a1/2,-a3/2,-a5/2,1],[-(a1^2 + 4*a2)/20,0,0,0,1/10]);
  return ApplyW(aa,tr),tr;
end function;

// Testing whether two odd genus 2 curves are isomorphic.
// This is not the same as the existing "IsIsomorphic" in Magma
// for hyperelliptic curves, since we require that our isomorphisms
// preserve the marked Weierstrass point (at infinity).

function IsIsomorphic_ShorterW(aa,bb)
  aa := [aa[i] : i in [2,4,6,7,8]];
  bb := [bb[i] : i in [2,4,6,7,8]];
  ii := [i : i in [1..5] | aa[i] ne 0];
  jj := [i : i in [1..5] | bb[i] ne 0];
  if ii ne jj then return false,_; end if;
  nn := [aa[i]/bb[i] : i in ii];
  i0,ee := XGCD(ii);
  uu := &*[nn[r]^ee[r] : r in [1..#ii]];
  nn1 := [uu^(Integers()!(i/i0)) : i in ii];
  if nn ne nn1 then return false,_; end if;
  flag,u := IsPower(uu,2*i0);
  if not flag then return false,_; end if;
  return true,[0,0,0,0,u];
end function;

function IsIsomorphic_g2(aa,bb)
  aas,tr := ShorterW(aa);
  bbs,tr1 := ShorterW(bb);
  flag,trs := IsIsomorphic_ShorterW(aas,bbs);
  if not flag then return false,_; end if;
  return true,ComposeW(ComposeW(tr,trs),InverseW(tr1)); 
end function;

print "Section 9 : Weierstrass models";

function WeierstrassModel(R,aa);
  K := Universe(aa);
  P<x> := PolynomialRing(K);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  h := a1*x^2 + a3*x + a5;
  f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
  return NormalForm(R,h,P!1,f);
end function;

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);

// Our definition of a Weierstrass model

phiW := -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 - v2*v6*v8 - a4*v2*v7*v9
  + a2*v2*v8*v9 - v3*v5*v8 - v3*v6*v9 + a8*v3*v7*v8 - a6*v3*v7*v9
  - v4*v5*v9 + a10*v4*v7*v8 - a5*v5*v7*v8 + a3*v5*v7*v9 - a1*v5*v8*v9;
assert #Terms(phiW) eq 16;

assert phiW eq WeierstrassModel(R,[a1,a2,a3,a4,a5,a6,a8,a10]);

// [Rains and Sam, Proposition 2.1]

c3,c6,c9,c12,c15,c18,c24,c30 := Explode([a1,-a2,-a3,a4,a5,-a6,a8,-a10]);

phiRS := v2*v6*v7 + v2*v5*v8 + v3*v4*v8 + v1*v6*v9 + v3*v5*v7 + v2*v4*v9
  + v1*v7*v8 + v4*v5*v6 - c3*v2*v5*v7 - c6*v2*v4*v7 + c9*v1*v4*v8
  - c12*v1*v4*v7 + c15*v2*v3*v5 + c18*v1*v4*v5 + c24*v1*v3*v4 + c30*v1*v2*v3;
assert #Terms(phiRS) eq 16;

// This is equivalent to our definition of a Weierstrass model

tr := <1,Matrix(K,9,9,[
    [ 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
    [ 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
    [ 0, 0, 0, -1, 0, 0, 0, a1, 0 ],
    [ 0, 0, 0, 0, 0, 0, 0, 0, -1 ],
    [ 0, 0, -1, 0, 0, 0, 0, 0, 0 ],
    [ 0, 0, 0, 0, 0, -1, 0, 0, 0 ],
    [ 0, -1, 0, 0, 0, 0, 0, -a5, 0 ],
    [ 0, 0, 0, 0, 1, 0, -a8, 0, 0 ],
    [ -1, 0, 0, 0, 0, 0, a4*a5, 0, 0 ]])>;
assert Apply(phiRS,tr) eq phiW;
assert Determinant(tr[2]) eq -1;

// The normal forms algorithm gives a convenient way of finding
// this transformation

phi0,_,_,_,tr0 := ToNormalForm(phiRS,[0,0,0,0,0,0,0,0,1]);
assert phi0 eq phiW;
assert tr0 eq tr;

// The proof of Lemma 9.4

function ChangeOfBasisMatrix(tr,aa)
  r,s0,s1,s2,u := Explode(tr);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  T := Matrix(9,9,[
    [ 1, 3*r, 3*r^2, r^3, 0, -a1*r - s1, -5*r^4*s0 - 8*a1*r^4 + r^3*s1 + (a1^2 -
    4*a2)*r^3*s0 + (-4*a1*a2 - 4*a3)*r^3 - 13*r^2*s2 + 2*a1*r^2*s1*s0 + 
    a1^2*r^2*s1 + (a1*a3 - 3*a4)*r^2*s0 + (-2*a1*a4 - a2*a3 - 6*a5)*r^2 + 
    4*a1*r*s2*s0 + (a1^2 - 4*a2)*r*s2 + 2*a3*r*s1*s0 + a1*a3*r*s1 + (a1*a5 - 
    2*a6)*r*s0 + (-a1*a6 - 2*a2*a5)*r + 4*s2*s1*s0 + 2*a1*s2*s1 + a3*s2*s0 - 
    a4*s2 + 2*a5*s1*s0 + a1*a5*s1 - a8*s0, -r^3*s0 + a1*r^3 + a3*r^2 + 3*r*s2 + 
    a5*r, 3*r^2*s0 - 2*a1*r^2 - 3*r*s1 - a3*r - s2 ],
    [ 0, 1, 2*r, r^2, 0, 0, r^2*s1 - 2*r*s2, -r^2*s0 + s2, 2*r*s0 - s1 ],
    [ 0, 0, 1, r, 0, 0, r*s1 - s2, -r*s0, s0 ],
    [ 0, 0, 0, 1, 0, 0, s1, -s0, 0 ],
    [ 0, s0, s1, s2, 1, -r, -6*r^4 + a1*r^3*s0 - 4*a2*r^3 + a3*r^2*s0 - 2*a4*r^2
    + 2*r*s2*s0 + 3*a1*r*s2 + a5*r*s0 - a6*r + s2*s1 + a3*s2, 2*r^3 + a2*r^2 - 
    s2*s0 - a1*s2, -6*r^2 - 2*a2*r + s1*s0 + a1*s1 ],
    [ 0, 0, 0, 0, 0, 1, 4*r^3 - a1*r^2*s0 + 2*a2*r^2 - a3*r*s0 + a4*r - 2*s2*s0 
    - a1*s2 - a5*s0, -r^2, 2*r ],
    [ 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
    [ 0, 0, 0, 0, 0, 0, -2*r, 1, 0 ],
    [ 0, 0, 0, 0, 0, 0, r^2, -r, 1 ]]);
  return <1/u^15,T*DiagonalMatrix([u^j : j in [9,7,5,3,8,6,0,2,4]])>;
end function;

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
KK<r,s0,s1,s2,u> := FunctionField(K,5);
aaa := ApplyW(aa,[r,s0,s1,s2,u]);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(KK,9);
tr := ChangeOfBasisMatrix([r,s0,s1,s2,u],aa);
assert tr[1]^3*Determinant(tr[2]) eq u^(-1);
assert Apply(WeierstrassModel(R,aa),tr) eq WeierstrassModel(R,aaa);

// The matrices recorded in the proof of Lemma 9.4

T := Matrix(KK,9,9,[
  [ 1, 3*r, 3*r^2, r^3, 0, -a1*r, T17, T18, -2*a1*r^2 - a3*r ],
  [ 0, 1, 2*r, r^2, 0, 0, 0, 0, 0 ],
  [ 0, 0, 1, r, 0, 0, 0, 0, 0 ],
  [ 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
  [ 0, 0, 0, 0, 1, -r, T57, 2*r^3 + a2*r^2, -6*r^2 - 2*a2*r ],
  [ 0, 0, 0, 0, 0, 1, T67, -r^2, 2*r ],
  [ 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
  [ 0, 0, 0, 0, 0, 0, -2*r, 1, 0 ],
  [ 0, 0, 0, 0, 0, 0, r^2, -r, 1 ]])
  where T17 is -2*(a1*r^4 + 2*a3*r^3 + 3*a5*r^2) + a1*T57 - a2*(a3*r^2 + 2*a5*r)
  where T18 is a1*r^3 + a3*r^2 + a5*r
  where T57 is -(6*r^4 + 4*a2*r^3 + 2*a4*r^2 + a6*r)
  where T67 is 4*r^3 + 2*a2*r^2 + a4*r;
assert ChangeOfBasisMatrix([r,0,0,0,1],aa) eq <1,T>;

T := Matrix(R,9,9,[
  [ 1, 0, 0, 0, 0, -s1, T17, 0, -s2 ],
  [ 0, 1, 0, 0, 0, 0, 0, s2, -s1 ],
  [ 0, 0, 1, 0, 0, 0, -s2, 0, s0 ],
  [ 0, 0, 0, 1, 0, 0, s1, -s0, 0 ],
  [ 0, s0, s1, s2, 1, 0, s2*(s1 + a3), -s2*(s0 + a1), s1*(s0 + a1) ],
  [ 0, 0, 0, 0, 0, 1, T67, 0, 0 ],
  [ 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
  [ 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
  [ 0, 0, 0, 0, 0, 0, 0, 0, 1 ]])
  where T17 is s1*(2*s0 + a1)*(2*s2 + a5) + s0*s2*a3 - s2*a4 - s0*a8
  where T67 is -s2*a1 - s0*a5 - 2*s0*s2;
assert ChangeOfBasisMatrix([0,s0,s1,s2,1],aa) eq <1,T>;

print "Section 12 : Modifying the invariants";

function fpolynomials(bb,x)
  c4,c6,c8,c10 := Explode(cInvariants_from_bInvariants(bb));
  f2 := x;
  f4 := (x^2 - c4)/(2^2*5);
  f6 := (x^3 - 3*c4*x + 2*c6)/(2^3*5^2);
  f8 := (x^4 - 6*c4*x^2 + 8*c6*x - c8)/(2^7*5^3);
  f10 := (x^5 - 10*c4*x^3 + 20*c6*x^2 - 5*c8*x + 4*c10)/(2^8*5^5);
  return [f2,f4,f6,f8,f10];
end function;

R<b2,b4,b6,b8,b10,la> := PolynomialRing(QQ,6);
P<x> := PolynomialRing(R);
bb := [b2,b4,b6,b8,b10];
ff := fpolynomials(bb,x);
assert forall{i : i in [1..5] | Evaluate(ff[i],b2) eq bb[i]};
assert [Evaluate(f,b2 + 20*la) - Evaluate(f,b2): f in ff] eq [
  20*la,
  2*b2*la + 20*la^2,
  6*b4*la + 6*b2*la^2 + 40*la^3,
  b6*la + 3*b4*la^2 + 2*b2*la^3 + 10*la^4,
  2*b8*la + b6*la^2 + 2*b4*la^3 + b2*la^4 + 4*la^5 ];

R<a1,a2,a3,a4,a5,a6,a8,a10> := PolynomialRing(QQ,8);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
b2,b4,b6,b8,b10 := Explode(bInvariants(aa));
R4 := PolynomialRing(Integers(4),8);
R8 := PolynomialRing(Integers(8),8);
assert R8!(b6^2 + 4*b4*b8 + 4*b2*b10 - a3^4) eq 0;
assert R4!(b2*b6^2 - b4^2*b6 + 2*b2*b4*b8) eq 0;
assert R4!(b2*b8^2 - b4^2*b10) eq 0;

R<b2,b4,b6,b8,b10> := PolynomialRing(QQ,5);
P<la> := PolynomialRing(R);
PP<x> := PolynomialRing(P);
f2,f4,f6,f8,f10 := Explode(fpolynomials([b2,b4,b6,b8,b10],x));
R4 := PolynomialRing(Integers(4),5);
R8 := PolynomialRing(Integers(8),5);

f := f6^2 + 4*f4*f8 + 4*f2*f10;
assert Evaluate(f,b2) eq b6^2 + 4*b4*b8 + 4*b2*b10;
ff := Coefficients(Evaluate(f,b2 + 20*la) - Evaluate(f,b2));
assert forall{fi : fi in ff | R8!Numerator(fi) eq 0};

f := f2*f6^2 - f4^2*f6 + 2*f2*f4*f8;
assert Evaluate(f,b2) eq b2*b6^2 - b4^2*b6 + 2*b2*b4*b8;
ff := Coefficients(Evaluate(f,b2 + 20*la) - Evaluate(f,b2));
ff[2] +:= 4*b4*(b2*b6 - b4^2)/2;
assert forall{fi : fi in ff | R4!Numerator(fi) eq 0};

f := f2*f8^2 - f4^2*f10;
assert Evaluate(f,b2) eq b2*b8^2 - b4^2*b10;
ff := Coefficients(Evaluate(f,b2 + 20*la) - Evaluate(f,b2));
ff[2] +:= 4*b8*(b2*b6 - b4^2)/2;
ff[3] -:= 4*(b2*b6^2 - b4^2*b6 + 2*b2*b4*b8)/4;
ff[4] +:= 4*b4*(b2*b6 - b4^2)/2;
assert forall{fi : fi in ff | R4!Numerator(fi) eq 0};

print "Section 13 : Covariants, contravariants and evaluation algorithms";

// A highest weight vector calculation showing that there is a
// unique degree 3 covariant D : wedge^3 V -> wedge^2 V* tensor S^2 V

R := RootDatum("A8");
mydot := func<VV,mm,WW,nn|
  &+[Integers()|mm[i]*nn[j] : i in [1..#mm],j in [1..#nn] | VV[i] eq WW[j]]>;
VV,mm := DecomposeSymmetricPower(R,3,[0,0,1,0,0,0,0,0]);
WW,nn := DecomposeTensorProduct(R,[2,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0]);
assert mydot(VV,mm,WW,nn) eq 1;

// The same method shows there is a unique degree 6 covariant
// Omega : wedge^3 V -> wedge^2 V* tensor wedge^2 V
// This takes about 15 seconds - so has been commented out

// time VV,mm := DecomposeSymmetricPower(R,6,[0,0,1,0,0,0,0,0]);
// WW,nn := DecomposeTensorProduct(R,[0,1,0,0,0,0,0,0],[0,0,0,0,0,0,1,0]);
// assert mydot(VV,mm,WW,nn) eq 1;

// The same method shows there is a unique degree 9 covariant
// Xi : wedge^3 V -> S^2 V* tensor wedge^2 V
// This takes about 20 minutes - so has been commented out

// time VV,mm := DecomposeSymmetricPower(R,9,[0,0,1,0,0,0,0,0]);
// WW,nn := DecomposeTensorProduct(R,[0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,2]);
// assert mydot(VV,mm,WW,nn) eq 1;

// Evaluation algorithms

function eps(ii)
  if #Set(ii) lt #ii then return 0; end if;
  Sort(~ii,~pi);
  return Sign(pi);
end function;

function AltMat(elts);
  M := Matrix(9,9,[<ii2[r,1],ii2[r,2],elts[r]>: r in [1..#ii2]]);
  return M - Transpose(M);
end function;

// We give two functions for computing the covariant D. The first is a
// naive implementation of the formula in the paper (due to Katanova).
// The second is significantly faster.

function Compute_D_slow(phi)
  R := Parent(phi);
  a := [[[eps([i,j,k])*MC(phi,R.i*R.j*R.k): k in [1..9]]:j in [1..9]]:i in [1..9]];
  assert phi eq (1/6)*&+[a[i,j,k]*eps([i,j,k])*R.i*R.j*R.k : i,j,k in [1..9]];
  assert phi eq &+[a[i,j,k]*R.i*R.j*R.k : i,j,k in [1..9] | i lt j and j lt k];
  D := ZeroMatrix(R,9,9);
  for i1,i2,j1,j2,k1,k2 in [1..9] do
    if i1 lt i2 and j1 lt j2 and k1 lt k2 then
      if i1 lt j1 or (i1 eq j1 and i2 lt j2) then
        ll := [i : i in [1..9] | i notin [i1,i2,j1,j2,k1,k2]];
        if #ll eq 3 then
          l1,l2,l3 := Explode(ll);
          e := eps([i1,i2,j1,j2,k1,k2,l1,l2,l3]);
          for r,s in [1..9] do
	    qq := e*a[r,i1,i2]*a[s,j1,j2]*a[l1,l2,l3]*R.r*R.s;
	    D[k1,k2] +:= qq;
	    D[k2,k1] -:= qq;
          end for;
        end if;
      end if;
    end if;
  end for;
  return D;
end function;

function Compute_D_fast(phi)
  R := Parent(phi);
  coeffs := Eltseq_trivec(phi);
  A := AlternatingMatrix(phi);
  pfs := [Pfaffian(Matrix(4,4,[A[r,s]: r,s in i])): i in ii4];
  D := ZeroMatrix(R,9,9);
  for i in ii4 do
    i_c := [r : r in [1..9] | r notin i];
    for j in [[r,s] : r,s in i_c | r lt s] do    
      k := [r : r in i_c | r notin j];
      e := Sign(S9!(i cat j cat k));
      D[j[1],j[2]] +:= e*coeffs[Position(ii3,k)]*pfs[Position(ii4,i)];
    end for;
  end for;
  return D - Transpose(D),pfs;
end function;

// We give two functions for computing the covariants Omega and Xi.
// The first is a naive implementation of the formulae in the paper.
// The second is significantly faster.

function Compute_Omega_and_Xi_slow(D)
  R := BaseRing(D);
  d := [[[[(r eq s select 2 else 1)*MC(D[i,j],R.r*R.s)
          : s in [1..9]]: r in [1..9]]: j in [1..9]]: i in [1..9]];
  D1 := Matrix(R,9,9,[&+[d[i,j,r,s]*R.r*R.s : r,s in [1..9]]:i,j in [1..9]]);
  assert D eq (1/4)*(D1 - Transpose(D1));
  Omega := ZeroMatrix(BaseRing(R),36,36);
  for a,b in [1..36] do
    for e1,e2 in [1,-1] do
      if e1 eq 1 then i,j := Explode(ii2[a]); else j,i := Explode(ii2[a]); end if;
      if e2 eq 1 then k,l := Explode(ii2[b]); else l,k := Explode(ii2[b]); end if;
      Omega[a,b] +:= e1*e2*&+[d[i,s,k,r]*d[j,r,l,s]: r,s in [1..9]];
    end for;
  end for;
  Omega := (1/4)*Omega;
  Xi := ZeroMatrix(R,9,9);
  for k,l in [1..9] do
    printf ".";
    for i,j in [1..9] do
      qq := &+[d[q,r,k,p]*d[i,s,l,q]*d[j,p,r,s] : p,q,r,s in [1..9]];
      Xi[k,l] +:= qq*R.i*R.j;
    end for;
    if l eq 9 then print ""; end if;
  end for;
  Xi := (1/24)*(Xi - Transpose(Xi));
  return Omega,Xi;
end function;

function Compute_Omega_and_Xi_fast(D)
  R := BaseRing(D);
  M1 := Matrix(BaseRing(R),81,81,
    [Deriv(Deriv(D[s,i],j),r): r,s in [1..9], i,j in [1..9]]);
  M2 := M1*M0*Transpose(M1) where M0 is Matrix(BaseRing(R),81,81,
    [<9*(i - 1) + j,9*(j - 1) + i,1>: i,j in [1..9]]);
  Omega := (1/2)*Matrix(R,36,36,[w(a,b) - w(b,a): a,b in [1..9]| a lt b]) where w is
    func<a,b|Vector([M2[9*(a - 1) + i,9*(b - 1) + j]: i,j in [1..9]| i lt j])>;
  Xi1 := Matrix(R,9,81,[&+[M1[9*(r - 1) + i,9*(s - 1) + j]*R.r: r in [1..9]]
    : i,j in [1..9], s in [1..9]]);
  Xi2 := [ZeroMatrix(R,9,9): i in [1..9]];
  for ctr in [1..#ii2] do
    i,j := Explode(ii2[ctr]);
    M := AltMat(Omega[ctr]);
    Xi2[i] +:= M*R.j;
    Xi2[j] -:= M*R.i;
  end for;
  Xi2 := Matrix(R,81,9,[Xi2[i,j,l]: l in [1..9], i,j in [1..9]]);
  return Omega,(1/8)*Xi1*Xi2;
end function;

// The contraction map S^2 V x S^2 V^* -> K

function dot2(q1,q2)
  R := Parent(q2);
  return &+[Deriv(Deriv(q1,i),j)*MC(q2,R.i*R.j): i,j in [1..9] | i le j];
end function;

// The contraction map wedge^3 V x wedge^3 V^* -> K

function dot3(w1,w2)
  c1 := Eltseq_trivec(Trivector(AltMat(w1))); 
  c2 := Eltseq_trivec(Trivector(AltMat(w2)));
  return &+[c1[i]*c2[i] : i in [1..#ii3]];
end function;

// Function to rewrite a trivector as a 36-tuple of linear forms

tovec := func<phi|Vector([A[i,j]: i,j in [1..9] | i lt j])
  where A is AlternatingMatrix(phi)>;  

// Function for evaluating the invariants c4, c6, c8, c10,
// covariants Gamma1, Gamma7, Gamma13, Gamma19 and
// contravariants Gamma11^*, Gamma17^*, Gamma23^*, Gamma29^*. 

function InvariantsCovariantsContravariants(phi)
  R := Parent(phi);
  mons := [R.i*R.j*R.k : i,j,k in [1..9] | i lt j and j lt k];
  D,pfs := Compute_D_fast(phi);
  Omega,Xi := Compute_Omega_and_Xi_fast(D);
  coeffs := [];
  for i in ii3 do
    i_c := [r : r in [1..9] | r notin i];
    coeff := 0;
    for j in [[r,s] : r,s in i_c | r lt s] do    
      k := [r : r in i_c | r notin j];
      e := Sign(S9!(i cat j cat k));
      coeff +:= e*dot2(pfs[Position(ii4,k)],Xi[j[1],j[2]]);
    end for;
    Append(~coeffs,coeff);
  end for;
  Gamma11 := (-1/9)*&+[coeffs[i]*mons[i] : i in [1..84]];
  g1 := tovec(phi);
  g11 := tovec(Gamma11);
  g7 := g1*Omega;
  c4 := (1/3)*dot3(g1,g11);
  g13 := g7*Omega - 6*c4*g1;
  c6 := (1/9)*dot3(g7,g11);
  g19 := g13*Omega - 8*c6*g1;
  c8 := (1/3)*dot3(g13,g11);
  c10 := (1/3)*dot3(g19,g11);
  Omega := Transpose(Omega);
  g17 := g11*Omega;
  g23 := g17*Omega - 6*c4*g11;
  g29 := g23*Omega - 8*c6*g11;
  covs := [Trivector(AltMat(g)) : g in [g1,g7,g13,g19]];
  contras := [Trivector(AltMat(g)) : g in [g11,g17,g23,g29]];
  return [c4,c6,c8,c10],covs,contras;
end function;

IndentPush();

print "Testing the evaluation algorithms";

// A randomly chosen trivector

R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(QQ,9);
mons := [R.i*R.j*R.k : i,j,k in [1..9] | i lt j and j lt k];
phi := &+[Random([-5..5])*m : m in mons];

// Checking the two functions for computing D give the same answer.

print "Computing the covariant D (slow method)";
time D1 := Compute_D_slow(phi);
print "Computing the covariant D (quick method)";
time D,pfs := Compute_D_fast(phi);
assert D eq D1;

// Checking the two functions for computing Omega ans Xi give the same answer.

print "Computing the covariants Omega and Xi (slow method)";
time Omega1,Xi1 := Compute_Omega_and_Xi_slow(D);
print "Computing the covariants Omega and Xi (quick method)";
time Omega,Xi := Compute_Omega_and_Xi_fast(D);
assert Omega eq Omega1;
assert Xi eq Xi1;

print "Computing the invariants, covariants and contravariants";

time invs,covs,contras := InvariantsCovariantsContravariants(phi);

c4,c6,c8,c10 := Explode(invs);

// Equation (13.1) : Alternative formulae for the invariants

assert Trace(Omega^2) eq 2^2*3^3*c4;
assert Trace(Omega^3) eq 2^3*3^3*c6;
assert Trace(Omega^4) eq 2^2*3^2*(2*3^2*c4^2 + c8);

// Remark 13.4

assert Omega^4 - 6*c4*Omega^2 - 8*c6*Omega - c8 eq 0;

// Equations (13.2) and (13.3) : Using Omega to generate new covariants
// from old, and likewise for the contravariants.

M := Matrix(R,4,4,[[0,1,0,0],[6*c4,0,1,0],[8*c6,0,0,1],[c8,0,0,0]]);
cp := CharacteristicPolynomial(M);
assert cp eq x^4 - 6*c4*x^2 - 8*c6*x - c8 where x is Parent(cp).1;
covmat := Matrix(R,4,36,[tovec(c): c in covs]);
assert covmat*Omega eq M*covmat;                   // Equation (13.2)
contramat := Matrix(R,4,36,[tovec(c): c in contras]);
assert contramat*Transpose(Omega) eq M*contramat;  // Equation (13.3)

// Dotting together the covariants and contravariants gives the
// matrix of invariants whose determinant is the discriminant

M := InvariantMatrix(invs);
dot := func<phi1,phi2|&+[MC(phi1,m)*MC(phi2,m): m in mons]>;
assert Matrix(4,4,[dot(c1,c2): c2 in contras,c1 in covs]) eq 3*M;

/*
// Remark 13.5 : Computing Katanova's covariant C
// This takes about 20 seconds - so has been commented out

a := [[[eps([i,j,k])*MC(phi,R.i*R.j*R.k): k in [1..9]]:j in [1..9]]:i in [1..9]];
C := ZeroMatrix(K,84,84);
time for x,y in [1..84] do
  k1,k2,k3 := Explode(ii3[x]);
  l1,l2,l3 := Explode(ii3[y]);
  for r,j1,j2 in [1..9] do
    e := eps([r,j1,j2,k1,k2,k3,l1,l2,l3]);
    if j1 lt j2 and e ne 0 then
      for s,i1,i2 in [1..9] do
        if i1 lt i2 and #{s,i1,i2} eq 3 then 
          ee := eps([s,i1,i2]);
          z := Position(ii3,Sort([s,i1,i2]));
          C[y,z] +:= e*ee*a[r,i1,i2]*a[s,j1,j2]*a[k1,k2,k3];
        end if;
      end for;
    end if;
  end for;
  if y eq 84 then printf "."; end if;
  if [x,y] eq [84,84] then print ""; end if;
end for;
assert Trace(C^4) eq 2^3*3^3*7*c4;
assert Trace(C^6) eq -2^4*3^3*7*13*c6;
assert Trace(C^8) eq 3^2*7*19*(3^4*193*c4^2 + 11*199*c8)/5^2;
assert Trace(C^10) eq -3^3*7*13*(3^2*2521*c4*c6 + 11*61*c10)/2;
*/

IndentPop();

// Revisiting the examples we used for testing our normal forms algorithm.

for ctr in [1..#test_data] do
  p,phi,aa := Explode(test_data[ctr]);
  P<x> := PolynomialRing(GF(p));
  Rp := PolynomialRing(GF(p),9);
  a1,a2,a3,a4,a5,a6,a8,a10 := Explode(aa);
  h := a1*x^2 + a3*x + a5;
  f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
  C := HyperellipticCurve(f,h);
  invs := InvariantsCovariantsContravariants(Rp!phi);
  c4,c6,c8,c10 := Explode(invs);
  hh := x^5 - 250*c4*x^3 + 2500*c6*x^2 - 3125*c8*x + 12500*c10;
  C1 := HyperellipticCurve(hh);
  assert IsIsomorphic(C,C1);
end for;

// A function inspired by the ideas in Section 12. Given a
// trivector with integer coefficients, we compute a Weierstrass
// equation for the associated odd genus 2 curve, that has integer
// coefficients, and the same discriminant as the trivector.

function Get_Genus2_Curve(phi)
  assert forall{c : c in Coefficients(phi) | IsCoercible(Integers(),c)};
  invs := InvariantsCovariantsContravariants(phi);
  c4,c6,c8,c10 := Explode(ChangeUniverse(invs,Integers()));
  a1 := c4 mod 2;
  assert exists(b2){a1^2 + 4*a2 : a2 in [-2..2] |
    GF(5)!c4 eq (a1^2 + 4*a2)^2 and GF(5)!c6 eq (a1^2 + 4*a2)^3};  
  b4 := (b2^2 - c4)/(2^2*5);
  b6 := (b2^3 - 3*c4*b2 + 2*c6)/(2^3*5^2);
  b8 := (b2^4 - 6*c4*b2^2 + 8*c6*b2 - c8)/(2^7*5^3);
  b10 := (b2^5 - 10*c4*b2^3 + 20*c6*b2^2 - 5*c8*b2 + 4*c10)/(2^8*5^5);
  a3 := (Integers()!b6) mod 2;
  a5 := (Integers()!b10) mod 2;
  a2 := (b2 - a1^2)/4;
  a4 := (b4 - a1*a3)/2;
  a6 := (b6 - 2*a1*a5 - a3^2)/4;
  a8 := (b8 - a3*a5)/2;
  a10 := (b10 - a5^2)/4;
  aa := [Integers()|a1,a2,a3,a4,a5,a6,a8,a10];
  assert cInvariants(aa) eq invs;
  return aa;
end function;

// Testing the above function on some random examples

R := PolynomialRing(QQ,9);
mons := [R.i*R.j*R.k : i,j,k in [1..9] | i lt j];
for ctr in [1..5] do
  phi := &+[Random([-1..1])*m : m in mons];
  aa := Get_Genus2_Curve(phi);
end for;

print "Section 14 : Minimal models and local solubility";

// The proof of Lemma 14.1. This asserts that a trivector in one of our
// normal forms has the same invariants as the Weierstrass equation
// (for an odd genus 2 curve) with which we started.

// The case d = 0 verifies that our evaluation algorithms do indeed
// compute c4, c6, c8, c10 as defined in Theorem 10.5.

// Case d = 0

K<a1,a2,a3,a4,a5,a6,a8,a10> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f := x^5 + a2*x^4 + a4*x^3 + a6*x^2 + a8*x + a10;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,P!1,f);
invs := InvariantsCovariantsContravariants(phi);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
assert cInvariants(aa) eq invs;

// Case d = 1

K<a1,a3,a5,bb2,cc2,cc4,cc6,cc8> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x + bb2;
f2 := x^4 + cc2*x^3 + cc4*x^2 + cc6*x + cc8;
f := f1*f2;
a10,a8,a6,a4,a2 := Explode([Coefficient(f,i): i in [0..4]]);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
invs := InvariantsCovariantsContravariants(phi);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
assert cInvariants(aa) eq invs;

// Case d = 2

K<a1,a3,a5,bb2,bb4,cc2,cc4,cc6> := FunctionField(QQ,8);
P<x> := PolynomialRing(K);
h := a1*x^2 + a3*x + a5;
f1 := x^2 + bb2*x + bb4;
f2 := x^3 + cc2*x^2 + cc4*x + cc6;
f := f1*f2;
a10,a8,a6,a4,a2 := Explode([Coefficient(f,i): i in [0..4]]);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := NormalForm(R,h,f1,f2);
invs := InvariantsCovariantsContravariants(phi);
aa := [a1,a2,a3,a4,a5,a6,a8,a10];
assert cInvariants(aa) eq invs;

// Example 14.9

K<[m]> := FunctionField(QQ,27);
KK<p> := PolynomialRing(K);
M := [Matrix(K,3,3,[m[j + 3*(i-1) + 9*(k-1)]: i,j in [1..3]]): k in [1..3]];
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(KK,9);
phi := v1*v2*v3 + p*v4*v5*v6 + p^2*v7*v8*v9;
phi +:= p*&+[M[i,j,k]*R.i*R.(j+3)*R.(k+6) : i,j,k in [1..3]];
F := ExactQuotient(CobleCubic(phi),p^3);
F1 := &+[Evaluate(MC(F,mon),0)*mon : mon in Monomials(F)];
assert F1 eq -Determinant(v1*M[1] + v2*M[2] + v3*M[3]);

// Remark 14.10

K<a2,a3,a4> := FunctionField(QQ,3);
E := EllipticCurve([0,a2,a3,a4,0]);
DeltaE := Discriminant(E);
M := [
  Matrix(K,3,3,[0,0,1,-a3,0,0,-a4,0,-a2]),
  Matrix(K,3,3,[0,0,0,-1,0,0,0,-1,0]),
  Matrix(K,3,3,[-1,0,0,0,-1,0,0,0,-1])];
R3<x,y,z> := PolynomialRing(K,3);
F := Determinant(&+[R3.i*ChangeRing(M[i],R3) : i in [1..3]]);
assert Discriminant(GenusOneModel(F)) eq DeltaE;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := v1*v2*v3 + v4*v5*v6 + v7*v8*v9;
phi +:= &+[M[i,j,k]*R.i*R.(j+3)*R.(k+6) : i,j,k in [1..3]];
invs := InvariantsCovariantsContravariants(phi);
Delta := Discriminant_g2(invs);
assert IsDivisibleBy(Numerator(Delta),Numerator(Discriminant(E)));
assert Evaluate(Delta,[0,1,0]) eq 3^18;
assert Evaluate(DeltaE,[0,1,0]) eq -3^3;
assert Evaluate(Delta,[1,1,1]) eq 19^7;
assert Evaluate(DeltaE,[1,1,1]) eq -19;

print "Section 15 : The Heisenberg group and Hesse models";

function HesseModel(R,aa)
  v1,v2,v3,v4,v5,v6,v7,v8,v9 := Explode([R.i: i in [1..9]]);
  a,b,c,d := Explode(aa);
  return a*(v1*v2*v3 + v4*v5*v6 + v7*v8*v9)
    + b*(v1*v4*v7 + v2*v5*v8 + v3*v6*v9)
    - c*(v1*v5*v9 + v2*v6*v7 + v3*v4*v8)
    - d*(v1*v6*v8 + v2*v4*v9 + v3*v5*v7);
end function;

// The formula for the discriminant factors over Q(z3)

Qz3<z3> := CyclotomicField(3);
K<a,b,c,d> := FunctionField(Qz3,4);

// Equation (15.3)

D := a*b*c*d*&*[(a + z*b + zz*c)*(a - z*b - zz*d)
               *(a - z*c + zz*d)*(b - z*c - zz*d) : z,zz in [1,z3,z3^2]];

// We return to working over the rationals.

K<a,b,c,d> := FunctionField(QQ,4);
D := K!D;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);
phi := HesseModel(R,[a,b,c,d]);
invs,covs,contras := InvariantsCovariantsContravariants(phi);

// The invariants of a Hesse model

p := a^6 + b^6 + c^6 - 10*(a^3*b^3 + b^3*c^3 + c^3*a^3);
q := (a^3 - b^3)*(b^3 - c^3)*(c^3 - a^3);
r := (a^3 + b^3 + c^3)*((a^3 + b^3 + c^3)^3 + 216*a^3*b^3*c^3);
sigma := (p^2 - r)/24;

c4 := p^2 - 20*sigma - 220*q*d^3 + 22*p*d^6 + d^12;
c6 := p^3 - 30*p*sigma + 100*q^2 + 170*p*q*d^3 - 17*(p^2 + 90*sigma)*d^6
  + 1870*q*d^9 - 17*p*d^12 + d^18;
c8 := 3*p^4 - 120*p^2*sigma + 800*p*q^2 + 40*(67*p^2 - 1800*sigma)*q*d^3
  - 4*(67*p^3 - 5940*p*sigma + 43800*q^2)*d^6 - 33040*p*q*d^9
  - 2*(1271*p^2 - 41940*sigma)*d^12 - 15720*q*d^15 - 268*p*d^18 + 3*d^24;
c10 := p^5 - 50*p^3*sigma + 500*p^2*q^2 + 50*(39*p^3 - 1800*p*sigma + 16000*q^2)*q*d^3
  - 15*(13*p^4 - 2490*p^2*sigma - 25400*p*q^2 + 90000*sigma^2)*d^6
  + 50*(1987*p^2 - 37800*sigma)*q*d^9 + 10*(941*p^3 - 30015*p*sigma - 1950*q^2)*d^12
  + 17850*p*q*d^15 + 10*(941*p^2 - 28755*sigma)*d^18
  - 29550*q*d^21 - 195*p*d^24 + d^30;

assert invs eq [c4,c6,c8,c10];
assert Discriminant_g2(invs) eq D^3;

// Comparing to the invariants in [CCR, Section 3.3]

CCR_invs := [
  -p^2 - 5*r + 1320*q*z^3 - 132*p*z^6 - 6*z^12,
 p^3 - 400*q^2 - 5*p*r - 680*p*q*z^3 + 323*p^2*z^6 - 255*r*z^6 - 7480*q*z^9
   + 68*p*z^12 - 4*z^18,
 2*p^4 - 800*p*q^2 - 5*p^2*r + 320*p^2*q*z^3 - 3000*q*r*z^3 - 722*p^3*z^6
   + 175200*q^2*z^6 + 990*p*r*z^6 + 33040*p*q*z^9 - 953*p^2*z^12 + 3495*r*z^12
   + 15720*q*z^15 + 268*p*z^18 - 3*z^24,
 13*p^5 - 6000*p^2*q^2 - 25*p^3*r + 21600*p^3*q*z^3 - 9600000*q^3*z^3
   - 45000*p*q*r*z^3 + 11790*p^4*z^6 - 4572000*p*q^2*z^6 - 37575*p^2*r*z^6
   + 28125*r^2*z^6 - 247200*p^2*q*z^9 - 945000*q*r*z^9 + 37155*p^3*z^12
   + 234000*q^2*z^12 - 150075*p*r*z^12 - 214200*p*q*z^15 + 30855*p^2*z^18
   - 143775*r*z^18 + 354600*q*z^21 + 2340*p*z^24 - 12*z^30 ]
 where z is d;
consts := [ 2^4*3^7*5, 2^6*3^9*5^2, 2^8*3^12*5^3, 2^10*3^16*5^5 ];
CCR_invs := [CCR_invs[i]/consts[i] : i in [1..4]];

invs1 := [ -250*c4, 2500*c6, -3125*c8, 12500*c10 ];
assert invs1 eq [(-2^2*3^3*5^2)^(i+1)*CCR_invs[i] : i in [1..4]];

// The covariants of a Hesse model

ss := [[-b,c,d,a],[c,-d,-a,b],[d,-a,b,c],[a,b,c,d]];
hat := func<h|[Evaluate(h,s): s in ss]>;

alpha1 := d;
alpha7 := -7*p*d + 3*d^7;
alpha13 := (8*p^2 - 25*r)*d - 1200*q*d^4 - 114*p*d^7 + 3*d^13;
alpha19 := (16*p^3 - 25*p*r - 8000*q^2)*d + 800*p*q*d^4 - (92*p^2 - 975*r)*d^7
 - 9200*q*d^10 - 107*p*d^13 + d^19;

// Comparing to the covariants in [CCR, Section 3.4]

CCR_covs := [ z, 7*p*z - 3*z^7, (11*r - 3*p^2)*z + 216*q*z^4 + 72*p*z^7,
  (p^3 - p*r - 468*q^2)*z - 24*p*q*z^4 + (66*r - 6*p^2)*z^7 - 288*q*z^10
  - 12*p*z^13 ] where z is d;
assert CCR_covs eq [ alpha1, -alpha7, -2/5*(alpha13 - 3*c4*alpha1),
  3/50*(alpha19 - c4*alpha7 + 2*c6*alpha1) ];

// The contravariants of a Hesse model

dd := func<f|Derivative(Numerator(f),Numerator(d))>;
beta11 := (1/12)*dd(c4);
beta17 := (1/6)*dd(c6);
beta23 := (1/24)*dd(c8);
beta29 := (1/30)*dd(c10);

cc := [hat(c) : c in [alpha1,alpha7,alpha13,alpha19]];
assert covs eq [HesseModel(R,c) : c in cc];
assert Determinant(Matrix(cc)) eq 2^11*5^6*D; // Remark 15.7

cc := [hat(c) : c in [beta11,beta17,beta23,beta29]];
assert contras eq [HesseModel(R,c): c in cc];
assert Determinant(Matrix(cc)) eq 2^13*5^9*D^2; // Remark 15.7

print "Section 17 : Explicit 3-congruences for genus 2 Jacobians";

// Remark 17.6

K<a1,a2,a3,a4,a6> := FunctionField(QQ,5);
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(K,9);

phi := v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 + v2*v6*v8 + a2*v2*v8*v9
  + a3*v3*v4*v9 - v3*v5*v8 + v3*v6*v9 - a6*v3*v7*v9 + a4*v3*v8*v9 - v4*v5*v9
  - v4*v7*v9 - a1*v5*v8*v9;

psi := -v4*v7*v8 + v4*v6*v9 - v1*v2*v3 - v3*v5*v7 - v3*v6*v8 + a6*v3*v6*v9
  - a1*v1*v2*v9 - v2*v5*v6 + v2*v8*v9 - a2*v2*v7*v9 + a4*v2*v6*v9 - v1*v5*v9
  - v1*v7*v9 - a3*v5*v6*v9;

_,covs := InvariantsCovariantsContravariants(phi);

G1,G7,G13,G19 := Explode(covs);
b2 := a1^2 + 4*a2;
assert psi eq (b2^3*G1 - b2^2*G7 + b2*G13 - G19)/8000;

// Example 17.7

aa := [1,12,1,-4,1,3,-1,0]; // coeffs of Weierstrass eqn for C
cc := cInvariants(aa);
assert Discriminant_g2(cc) eq 2^2*69031;
R<v1,v2,v3,v4,v5,v6,v7,v8,v9> := PolynomialRing(QQ,9);
P8 := Proj(R);
phi := WeierstrassModel(R,aa);

assert phi eq -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 - v2*v6*v8
  + 4*v2*v7*v9 + 12*v2*v8*v9 - v3*v5*v8 - v3*v6*v9 - v3*v7*v8 - 3*v3*v7*v9
  - v4*v5*v9 - v5*v7*v8 + v5*v7*v9 - v5*v8*v9;

invs,covs := InvariantsCovariantsContravariants(phi);
assert invs eq cc;
M := Matrix(QQ,4,84,[Eltseq_trivec(c): c in covs]);
M1 := LLL(Matrix(Basis(PureLattice(Lattice(M)))));
M1 := ChangeRing(M1,QQ);
vec := Vector(QQ,[2,2,0,-1])*Solution(M,M1);
assert vec eq (1/8000)*Vector(QQ,[261709,-4361,69,-1]);
psi := &+[vec[i]*covs[i] : i in [1..4]];
invs1,covs1 := InvariantsCovariantsContravariants(psi);

aa1 := [1,9,1,5,1,-66,104,-55]; // coeffs of Weierstrass eqn for C'
assert invs1 eq cInvariants(aa1);
assert Discriminant_g2(invs1) eq 2^2*101^3*69031;
MM := Matrix(QQ,4,84,[Eltseq_trivec(c): c in covs1]);
vec := Solution(MM,Vector(Eltseq_trivec(phi)));
assert vec eq (1/101)*(1/8000)*Vector(QQ,[710239,-21067,151,-3]);

// Remark 17.8

// The trivector psi is Q-equivalent to the trivector in Weierstrass
// form corresponding to our Weierstrass equation for C1.

// We compute this transformation explicitly.

// First we find a flex point on X_psi.

tr := ChangeOfBasisMatrix([QQ|0,-1,-1,-1,-1],aa);
assert Apply(phi,tr) eq phi;
TT := ChangeRing(tr[2],QQ);
km := KernelMatrix(Transpose(TT+1));
R4 := PolynomialRing(QQ,4);
forms := [&+[km[i,j]*R4.i : i in [1..4]]: j in [1..9]];
A := Evaluate(AlternatingMatrix(psi),forms);
pts := Points(Scheme(Proj(R4),Pfaffians(A,6)));
assert #pts eq 1;
flex_pt := P8![Evaluate(f,Eltseq(pts[1])): f in forms];
assert flex_pt eq P8![0,0,-1,-1,1,0,0,0,0];

// Our normal forms algorithm puts psi in Weierstrass form

psi1,h,f1,f2,tr := ToNormalForm(psi,flex_pt);
assert Degree(f1) eq 0;
a5,a3,a1 := Explode([Coefficient(h,i): i in [0..2]]);
a10,a8,a6,a4,a2 := Explode([Coefficient(f1*f2,i): i in [0..4]]);
aa1_temp := [a1,a2,a3,a4,a5,a6,a8,a10];
assert psi1 eq WeierstrassModel(R,aa1_temp);

// Adjusting to use the given Weierstrass equation for C1.

flag,tr1 := IsIsomorphic_g2(aa1_temp,aa1);
assert flag;
tr1 := ChangeOfBasisMatrix(tr1,aa1_temp);
tr := <tr[i]*tr1[i] : i in [1..2]>;
kappa := RationalGCD(Eltseq(tr[2]));
tr := <kappa^3*tr[1],(1/kappa)*tr[2]>;
assert Apply(psi,tr) eq WeierstrassModel(R,aa1);

// Example 17.9

aa := [1,-4,1,-9,0,-3,1,0]; // coeffs of Weierstrass eqn for C
cc := cInvariants(aa);
assert Discriminant_g2(cc) eq 23*31*449;
phi := WeierstrassModel(R,aa);

assert phi eq -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 - v2*v6*v8
  + 9*v2*v7*v9 - 4*v2*v8*v9 - v3*v5*v8 - v3*v6*v9 + v3*v7*v8 + 3*v3*v7*v9
  - v4*v5*v9 + v5*v7*v9 - v5*v8*v9;
    
invs,_,contras := InvariantsCovariantsContravariants(phi);
assert invs eq cc;
M := Matrix(QQ,4,84,[Eltseq_trivec(c): c in contras]);
M1 := LLL(Matrix(Basis(PureLattice(Lattice(M)))));
M1 := ChangeRing(M1,QQ);
vec := Vector(QQ,[-1,0,0,0])*Solution(M,M1);
assert vec eq (1/4000)*Vector(QQ,[1975,50,1,0]);

psi := &+[vec[i]*contras[i] : i in [1..4]];
invs1,_,contras1 := InvariantsCovariantsContravariants(psi);

aa1 := [1,-4,1,-17,1,22,11,132]; // coeffs of Weierstrass eqn for C'
assert invs1 eq cInvariants(aa1);
assert Discriminant_g2(invs1) eq -2^6*7^3*23^2*31^2*449^2;
MM := Matrix(QQ,4,84,[Eltseq_trivec(c): c in contras1]);
vec := Solution(MM,Vector(Eltseq_trivec(phi)));
la := 2^5*7^2*23*31*449;
assert vec eq (1/la)*(1/1000)*Vector(QQ,[ 1769900775, 27360275, -353637, 335 ]);

print "Section 18 : Visibility of Tate-Shafarevich groups";

IndentPush();

print "Example 18.3";

P<x> := PolynomialRing(QQ);

h := x^2 + x + 1;
f := x^5 + 12*x^4 - 4*x^3 + 3*x^2 - x;
C := HyperellipticCurve(f,h);
assert Discriminant(C) eq 2^2*69031;
print "C =",C;

h := x^2 + x + 1;
f := x^5 + 9*x^4 + 5*x^3 - 66*x^2 + 104*x - 55;
C1 := HyperellipticCurve(f,h);
assert Discriminant(C1) eq 2^2*101^3*69031;
print "C' =",C1;

J := Jacobian(SimplifiedModel(C));
assert #TorsionSubgroup(J) eq 5;
assert #TwoSelmerGroup(J) eq 1;

J1 := Jacobian(SimplifiedModel(C1));
assert #TorsionSubgroup(J1) eq 1;
assert #TwoSelmerGroup(J1) eq 2^2;

J1 := Jacobian(C1);
P1 := C1![1,-1] - C1![1,0,0];
P2 := C1![3,22] - C1![1,0,0];

// Checking these points are independent in J1(Q)/3J1(Q)

p := 13;
Pp := PolynomialRing(GF(p));
C1p := HyperellipticCurve(Pp!f,Pp!h);
J1p := Jacobian(C1p);
P1p := C1p![1,-1] - C1p![1,0,0];
P2p := C1p![3,22] - C1p![1,0,0];
G,iso := AbelianGroup(J1p);
assert InvariantFactors(G) eq [ 3, 99 ];
mat := Matrix(GF(3),[Eltseq(P @@ iso) : P in [P1p,P2p]]);
assert Rank(mat) eq 2;

MWdata := [
  [ x - 1, -1 ],
  [ x - 3, 22 ],
  [ x^2 - 4*x + 3, (23*x - 25)/2 ],
  [ x^2 - 4*x + 3, -17*x + 16 ] ];
assert [J1!pt : pt in MWdata ] eq [ P1, P2, P1 + P2, P1 - P2 ];

philist := [];
for ctr in [1..4] do
  U,V := Explode(MWdata[ctr]);
  f1 := U;
  f2 := ExactQuotient(-V^2 - h*V + f,f1);
  Append(~philist,NormalForm(R,2*V + h,f1,f2));
end for;

assert philist[1] eq -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7
  + v2*v7*v8 + v2*v7*v9 - v2*v8*v9 - v3*v5*v8 + 55*v3*v7*v9 - v4*v5*v9
  - v4*v6*v8 - 15*v4*v7*v8 - 50*v4*v7*v9 - v5*v6*v9 - 10*v5*v7*v8
  + v5*v8*v9;

vec := (1/8000)*Vector(QQ,[710239,-21067,151,-3]);
psilist := [];
for ctr in [1..4] do
  _,covs := InvariantsCovariantsContravariants(philist[ctr]);
  Append(~psilist,&+[vec[i]*covs[i] : i in [1..4]]);
end for;

assert psilist[1] eq 17*v1*v2*v7 + v1*v2*v8 - 33*v1*v2*v9
  - 35*v1*v3*v4 + 2*v1*v3*v5 + 35*v1*v3*v6 - 65*v1*v3*v7 - 15*v1*v3*v8
  + 2*v1*v3*v9 - 3*v1*v4*v5 - 2*v1*v4*v6 - 380*v1*v4*v7 - 3*v1*v4*v8
  - 20*v1*v4*v9 - 35*v1*v5*v7 + 145*v1*v6*v7 + 35*v1*v7*v8 + 35*v1*v7*v9
  - 180*v1*v8*v9 - 145*v2*v3*v4 - 35*v2*v3*v5 - 35*v2*v3*v6 + 137*v2*v3*v7
  - 35*v2*v3*v8 - 35*v2*v3*v9 + 2*v2*v4*v5 - 31*v2*v4*v6 - 182*v2*v4*v7
  + 19*v2*v4*v8 + 2*v2*v4*v9 - v2*v5*v6 - 132*v2*v5*v7 + 17*v2*v5*v9
  - 378*v2*v6*v7 - 50*v2*v6*v9 - 93*v2*v7*v8 + 727*v2*v7*v9 - 233*v2*v8*v9
  + 2*v3*v4*v6 + 945*v3*v4*v7 - 590*v3*v4*v8 - 1640*v3*v4*v9 - 20*v3*v5*v6
  + 120*v3*v5*v7 - 205*v3*v5*v8 - 65*v3*v5*v9 - 220*v3*v6*v7 + 48*v3*v6*v8
  - 172*v3*v6*v9 - 5587*v3*v7*v8 + 18780*v3*v7*v9 - 220*v3*v8*v9 + 5*v4*v5*v6
  + 145*v4*v5*v7 + 55*v4*v5*v8 - 235*v4*v5*v9 - 440*v4*v6*v7 - 432*v4*v6*v8
  + 605*v4*v6*v9 + 3591*v4*v7*v8 - 18008*v4*v7*v9 - 475*v4*v8*v9 - 2*v5*v6*v7
  - 66*v5*v6*v8 + 180*v5*v6*v9 + 153*v5*v7*v8 - 3417*v5*v7*v9 - 112*v5*v8*v9
  - 664*v6*v7*v8 - 3457*v6*v7*v9 - 33*v6*v8*v9 + 2175*v7*v8*v9;

min_mats := [
    [
        [ 101, -41, 99, -97, -164, 44, -15, 89, -65 ],
        [ 0, 201, 117, 218, 168, -266, 73, -18, 10 ],
        [ 0, -22, 26, -21, -18, 5, -13, -7, -10 ],
        [ 0, 6, 42, -27, -25, -42, -10, 29, -30 ],
        [ 0, -16, -170, 164, 199, 190, 88, -149, 171 ],
        [ 0, -53, 48, -53, -53, 5, -23, 0, -43 ],
        [ 0, -4, 5, -4, -4, -1, -3, 0, -2 ],
        [ 0, -29, -17, -29, -29, 46, -13, 0, 1 ],
        [ 0, -6, -1, -6, -6, 7, -5, 0, -1 ]
    ],
    [
        [ -773, -806, 189, -658, 557, -2464, 1261, 3143, 1425 ],
        [ -103, -1, 31, -230, 230, -703, 409, 665, 190 ],
        [ -26, -13, -1, -10, 10, -47, 13, 58, 11 ],
        [ 15, -10, 33, -30, 30, -69, 89, 44, 54 ],
        [ -156, 63, -180, 218, -218, 615, -698, -432, -448 ],
        [ 15, 15, 0, 18, -18, 77, -44, -92, -75 ],
        [ -3, -3, 0, -2, 2, -9, 4, 12, 4 ],
        [ 8, 8, 0, 37, -37, 117, -72, -125, -39 ],
        [ 0, 0, 0, 3, -3, 12, -9, -12, -8 ]
    ],
    [
        [ -1267, -1681, -1151, -612, -695, 139, 728, -1138, -2145 ],
        [ 306, 312, 238, 62, 134, -58, -110, 254, 414 ],
        [ -66, -82, -42, -28, -86, -26, -8, -108, -86 ],
        [ -209, -293, -189, -8, -271, -105, -74, -398, -335 ],
        [ 573, 693, 295, 176, 647, 237, 154, 930, 529 ],
        [ 158, 230, 50, 88, 442, 210, 196, 440, 34 ],
        [ 30, 34, 18, -8, 26, 14, 4, 48, 30 ],
        [ 202, 258, 84, -42, 236, 98, 76, 356, 182 ],
        [ -16, -36, 4, -16, -68, -32, -36, -68, 0 ]
    ],
    [
        [ -529, 303, -320, -364, -78, -556, -23, -442, -522 ],
        [ 63, -29, 25, 60, -4, 87, 4, 30, 54 ],
        [ -14, 23, -29, -11, 9, -6, -9, -44, -36 ],
        [ 131, -142, 124, 16, 32, 63, -32, 193, 216 ],
        [ -211, 210, -150, -124, 20, -195, -20, -300, -228 ],
        [ -65, 104, -82, 0, 9, 9, -9, -156, -104 ],
        [ 9, -8, 4, 0, 4, 4, -4, 9, 8 ],
        [ 52, -78, 47, 0, 16, 16, -16, 83, 78 ],
        [ 2, -11, 11, 0, -4, -4, 4, 17, 11 ]
    ]
];

min_mats := [Matrix(QQ,9,9,m): m in min_mats];
trlist := [<1/101^3/[1,1,2^5,1][i],min_mats[i]> : i in [1..4]];
psilist1 := [Apply(psilist[i],trlist[i]): i in [1..4]];

// print [Eltseq_trivec(x): x in psilist1];
print psilist1;

assert psilist1 eq [

  -v1*v2*v8 + v1*v3*v5 + v1*v3*v7 - v1*v4*v6 - v2*v3*v9 + v2*v4*v7 - v2*v4*v9
  + v3*v5*v6 + v3*v5*v7 - v4*v5*v7 - v4*v6*v8 - v4*v6*v9 - v5*v7*v9 - v5*v8*v9
  + v6*v7*v8 + v6*v8*v9,
  
  v1*v2*v5 - v1*v2*v9 - v1*v3*v5 - v1*v4*v8 + v1*v5*v9 + v2*v4*v7 - v2*v5*v7
  - v2*v6*v9 - v3*v4*v6 - v3*v6*v8 + v3*v7*v9 + v4*v6*v8 + v4*v7*v8 + v5*v6*v8
  - v5*v8*v9 + v6*v7*v8,
  
  v1*v2*v3 - v1*v3*v9 + v1*v5*v6 + v1*v7*v9 - v2*v3*v4 - v2*v3*v5 + v2*v4*v7
  - v2*v6*v9 + v2*v7*v8 + v3*v4*v8 - v3*v5*v7 - v3*v5*v8 - v4*v5*v7 + v4*v8*v9
  + v6*v7*v8 + v6*v8*v9,

  v1*v2*v9 + v1*v3*v6 - v1*v4*v5 + v2*v3*v7 + v2*v3*v8 + v2*v4*v7 - v2*v8*v9
  - v3*v5*v8 + v4*v5*v7 + v4*v5*v9 + v4*v6*v8 - v5*v6*v8 - v5*v7*v9 + v6*v7*v9
  + v6*v8*v9 - v7*v8*v9

];

smooth_pts := [
    [
        [ 1, 0, 1, 0, 1, 1, 1, 1, 0 ],
        [ 66738, 14483, 14502, 7957, 28235, 68874, 13586, 20215, 1 ]
    ],
    [
        [ 1, 1, 0, 0, 0, 1, 0, 0, 1 ],
        [ 5386, 60462, 45586, 25413, 6605, 10084, 24842, 19874, 1 ]
    ],
    [
        [ 0, 0, 1, 1, 0, 1, 1, 1, 1 ],
        [ 66386, 31034, 12317, 29684, 53864, 28347, 10689, 895, 1 ]
    ],
    [
        [ 1, 1, 0, 1, 1, 1, 1, 1, 1 ],
        [ 11408, 14685, 64486, 12050, 16809, 17247, 11973, 10657, 1 ]
    ]
];

print "Checking local solubility";

for i in [1..4] do
  invs := InvariantsCovariantsContravariants(psilist1[i]);
  assert Discriminant_g2(invs) eq 2^2*69031;
  pp := [2,69031];
  for j in [1..#pp] do
    p := pp[j];
    Rp := PolynomialRing(GF(p),9);
    A := AlternatingMatrix(Rp!psilist1[i]);
    XX := Scheme(Proj(Rp),Pfaffians(A,6));
    pt := XX!smooth_pts[i,j];
    assert Dimension(TangentSpace(pt)) eq 2;
  end for;
end for;

print "Example 18.4";

h := x^2 + x;
f := x^5 - 4*x^4 - 9*x^3 - 3*x^2 + x;
C := HyperellipticCurve(f,h);
assert Discriminant(C) eq 23*31*449;
print "C =",C;

h := x^2 + x + 1;
f := x^5 - 4*x^4 - 17*x^3 + 22*x^2 + 11*x + 132;
C1 := HyperellipticCurve(f,h);
assert Discriminant(C1) eq -2^6*7^3*23^2*31^2*449^2;
print "C' =",C1;

J := Jacobian(SimplifiedModel(C));
assert #TorsionSubgroup(J) eq 2^2;
assert #TwoSelmerGroup(J) eq 2^2;

J1 := Jacobian(SimplifiedModel(C1));
assert #TorsionSubgroup(J1) eq 2;
assert #TwoSelmerGroup(J1) eq 2^3;

J1 := Jacobian(C1);
P1 := C1![0,11] - C1![1,0,0];
P2 := C1![-2,-17] - C1![1,0,0];

// Checking these points are independent in J1(Q)/3J1(Q)

p := 613; 
Pp := PolynomialRing(GF(p));
C1p := HyperellipticCurve(Pp!f,Pp!h);
J1p := Jacobian(C1p);
P1p := C1p![0,11] - C1p![1,0,0];
P2p := C1p![-2,-17] - C1p![1,0,0];
G,iso := AbelianGroup(J1p);
assert InvariantFactors(G) eq [ 3, 6, 21570 ];
mat := Matrix(GF(3),[Eltseq(P @@ iso) : P in [P1p,P2p]]);
assert Rank(mat) eq 2;

MWdata := [
  [ x, 11 ],
  [ x + 2, -17 ],
  [ x^2 + 2*x, 14*x + 11 ],
  [ x^2 + 2*x, -(3*x - 22)/2 ] ];
assert [J1!pt : pt in MWdata ] eq [ P1, P2, P1 + P2, P1 - P2 ];

philist := [];
for ctr in [1..4] do
  U,V := Explode(MWdata[ctr]);
  f1 := U;
  f2 := ExactQuotient(-V^2 - h*V + f,f1);
  Append(~philist,NormalForm(R,2*V + h,f1,f2));
end for;

assert philist[1] eq -v1*v6*v7 + v1*v8*v9 + v2*v3*v4 - v2*v5*v7 + v2*v7*v8
  - 23*v2*v7*v9 - v3*v5*v8 - v4*v5*v9 - v4*v6*v8 + 17*v4*v7*v8 + 11*v4*v7*v9
  - v5*v6*v9 + 4*v5*v7*v8 + v5*v8*v9;

vec := (1/1000)*Vector(QQ,[ 1769900775, 27360275, -353637, 335 ]);
psilist := [];
for ctr in [1..4] do
  _,_,contras := InvariantsCovariantsContravariants(philist[ctr]);
  Append(~psilist,&+[vec[i]*contras[i] : i in [1..4]]);
end for;

min_mats := [
    [
        [ 5, -2, 4, 1, 2, -1, -3, 4, 6 ],
        [ 6, 0, -23, -11, -10, -8, 12, -23, 12 ],
        [ 150, -23, 253, -174, -163, -23, -105, 115, -39 ],
        [ -29, -1, -21, 55, 47, -4, 20, 49, -13 ],
        [ -7, -1, -4, 8, -3, -14, 12, -12, 11 ],
        [ 26, 6, 42, -23, -29, 43, -9, 18, 28 ],
        [ 197, -622, -398, 501, -554, -631, 185, -178, -176 ],
        [ -121, 73, -85, -70, 30, 25, -13, -97, -75 ],
        [ -22, 427, 69, -223, -174, 486, -152, 101, -39 ]
    ],
    [
        [ 0, 1, 3, -4, -3, -2, -2, 0, 3 ],
        [ -9, 11, 2, 14, -4, 12, 18, 0, 4 ],
        [ 57, -39, -51, -12, -82, 85, -45, -138, -102 ],
        [ 1, -8, -46, 36, -3, -9, 37, 70, -11 ],
        [ -2, -7, 0, -6, -7, -1, -5, -8, 15 ],
        [ -21, -14, 15, -31, -20, -4, -27, -24, -12 ],
        [ 94, 575, -191, 430, 331, 684, 84, 76, -477 ],
        [ -40, 64, -17, -31, 25, -95, -132, 28, -25 ],
        [ 54, -129, -68, 161, -150, -151, -286, -72, 362 ]
    ],
    [
        [ 0, 1, -3, -1, -2, 2, 2, 0, 0 ],
        [ 1, -4, -2, -13, 4, -4, -9, -18, -1 ],
        [ -52, -67, 19, -22, -8, 85, -5, -37, 52 ],
        [ -7, -11, -3, -1, 2, 11, -2, -5, 7 ],
        [ -2, -4, 0, -3, 0, 7, 1, -5, 2 ],
        [ -15, -12, 54, 6, 26, -27, -15, 2, -14 ],
        [ -18, -103, -117, -75, 26, 126, 35, -173, 165 ],
        [ 2, -6, -2, 4, -8, -8, 1, -27, -1 ],
        [ 31, -55, -127, 73, -162, 193, 178, 197, 21 ]
    ],
    [
        [ 4, -2, -6, 2, -6, 2, -2, 0, 0 ],
        [ -26, 4, 12, -38, 28, 14, -6, -10, 32 ],
        [ -13, 53, 73, 79, -23, -60, 36, 40, -31 ],
        [ 20, -12, -12, 0, -20, -8, -40, -12, 24 ],
        [ -14, -14, 2, -6, 2, 12, 4, -4, 10 ],
        [ -34, -9, 13, -29, -9, 19, 27, 0, -30 ],
        [ -10, -260, -96, -182, -208, 318, 222, -454, 232 ],
        [ -48, 12, 44, -24, 40, 120, 52, -112, 44 ],
        [ 138, -107, 65, 76, -77, -25, -21, 59, 179 ]
    ]
];

min_mats := [Matrix(QQ,9,9,m): m in min_mats];
trlist := [<1/(2^7*7^3*23*31*449^2*[-31,23,-1,2^4][i]),min_mats[i]> : i in [1..4]];
psilist1 := [Apply(psilist[i],trlist[i]): i in [1..4]];

// print [Eltseq_trivec(x): x in psilist1];
print psilist1;

assert psilist1 eq [

  v1*v3*v5 - v1*v4*v6 + v1*v5*v7 - v1*v8*v9 + v2*v3*v6 - v2*v4*v9 - v2*v5*v6
    - v2*v5*v8 - v3*v4*v8 + v3*v4*v9 - v3*v6*v7 + v3*v7*v9 - v4*v5*v7 - v6*v7*v8,
    
  v1*v2*v4 - v1*v3*v6 - v1*v3*v7 - v1*v5*v6 + v1*v5*v8 + v2*v4*v8 - v2*v5*v7
    + v2*v8*v9 + v3*v4*v8 - v3*v5*v9 + v4*v6*v9 - v6*v7*v8 - v6*v7*v9,

  v1*v3*v4 - v1*v3*v9 - v1*v5*v9 + v1*v6*v8 + v2*v3*v6 + v2*v4*v5 - v2*v7*v8
    - v2*v8*v9 - v3*v4*v6 + v3*v5*v7 + v4*v7*v8 + v5*v6*v7 + v6*v7*v9,

  v1*v2*v8 - v1*v3*v6 - v1*v3*v7 + v1*v3*v8 + v1*v4*v5 + v2*v3*v9 - v2*v4*v8
    + v2*v5*v6 + v2*v6*v8 - v2*v6*v9 - v3*v5*v7 - v4*v7*v9 - v5*v6*v9 + v6*v7*v8

];

smooth_pts := [
    [
        [ 11, 12, 22, 1, 1, 19, 0, 1, 1 ],
        [ 1, 6, 13, 21, 11, 19, 19, 20, 1 ],
        [ 97, 209, 407, 284, 141, 124, 25, 411, 1 ]
    ],
    [
        [ 19, 2, 6, 18, 4, 1, 22, 14, 1 ],
        [ 2, 2, 19, 29, 4, 4, 12, 24, 1 ],
        [ 174, 66, 230, 345, 380, 272, 316, 260, 1 ]
    ],
    [
        [ 4, 19, 10, 22, 12, 2, 7, 15, 1 ],
        [ 18, 16, 28, 1, 5, 23, 13, 21, 1 ],
        [ 27, 55, 113, 398, 2, 39, 3, 285, 1 ]
    ],
    [
        [ 5, 3, 3, 9, 8, 13, 10, 22, 1 ],
        [ 24, 24, 11, 8, 17, 7, 5, 28, 1 ],
        [ 105, 171, 429, 447, 425, 347, 429, 64, 1 ]
    ]
];

print "Checking local solubility";

for i in [1..4] do
  invs := InvariantsCovariantsContravariants(psilist1[i]);
  assert Discriminant_g2(invs) eq 23*31*449;
  pp := [23,31,449];
  for j in [1..#pp] do
    p := pp[j];
    Rp := PolynomialRing(GF(p),9);
    A := AlternatingMatrix(Rp!psilist1[i]);
    XX := Scheme(Proj(Rp),Pfaffians(A,6));
    pt := XX!smooth_pts[i,j];
    assert Dimension(TangentSpace(pt)) eq 2;
  end for;
end for;

IndentPop();

print "--------------------------------------------------------------";

// END OF FILE
