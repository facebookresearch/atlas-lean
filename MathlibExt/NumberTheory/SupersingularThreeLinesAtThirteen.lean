/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourLines13
open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra Polynomial
noncomputable section
public abbrev k := ZMod 13
public local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
public abbrev H := QuadraticAlgebra k (-8) (-5)
public local instance irreducibleH : Fact (∀ t : k,t^2≠(-8:k)+(-5)*t) := ⟨by decide +kernel⟩
public abbrev L := QuadraticAlgebra H (⟨8,1⟩:H) 0
public local instance irreducibleL : Fact (∀ t : H,t^2≠(⟨8,1⟩:H)+0*t) := ⟨by
  rintro ⟨a,b⟩; revert a b; decide +kernel⟩
public def r : L := ⟨⟨0,1⟩,0⟩
public def u : L := ⟨0,1⟩
public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,0,0,-3,-6⟩
public abbrev E := (W L).toAffine
private local instance smooth : E.IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
private def pt (x y : L) (h : y ^ 2 = x ^ 3 - 3 * x - 6) : E.Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr
    (by change y^2+0*x*y+0*y=x^3+0*x^2+(-3)*x+(-6); linear_combination h)))
public def P := pt r u (by decide +kernel)
public def Q := pt (8-r) ((10+9*r)*u) (by decide +kernel)
/-- Affine coordinates with a separate value for infinity. -/
public def xy : E.Point → Option (L×L)
  | .zero => none
  | .some x y _ => some (x,y)
private lemma xyInj : Function.Injective xy := by
  rintro (_|⟨x,y,h⟩) (_|⟨a,b,k⟩) eq <;> simp_all [xy]
public def frob (v : Option (L × L)) := v.map (fun z => (z.1 ^ 13, z.2 ^ 13))
/-- The nine multiples in the proposed basis of three-torsion. -/
public def grid (z : ZMod 3 × ZMod 3) := z.1.val • P + z.2.val • Q
public def action (z : ZMod 3 × ZMod 3) := (-z.2, z.1)
public def A (x : L) := 27-30*x^2
public def B (x : L) := 162+126*x-70*x^3
public def quotientJ (x : L) := 1728*(4*(A x)^3)/(4*(A x)^3+27*(B x)^2)
public def h (R : Type*) [CommRing R] : R[X] := X^4+7*X^2+2*X+10
public def modular (R : Type*) [CommRing R] : R[X] := X^4+6*X^3+7*X^2+7*X+1
public def fibers : Fin 4 → L := ![r,8-r,2+5*r,3+8*r]
private lemma fac : h k=(X^2+5*X+8)*(X^2+8*X+11) := by
  have p : (13:k[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) (by decide +kernel : (13:k)=0)
  unfold h; linear_combination -(X^3+4*X^2+9*X+6)*p
private lemma modfac : modular k=(X-5)^4 := by
  have p : (13:k[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) (by decide +kernel : (13:k)=0)
  unfold modular; linear_combination (2*X^3-11*X^2+39*X-48)*p
private lemma irr (a b : k) (hh : ∀ z : k,z^2+a*z+b≠0) : Irreducible (X^2+C a*X+C b : k[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have e : (X^2+C a*X+C b : k[X]).natDegree=2 := by compute_degree!
    rw [e]; decide
  · intro x; simpa [IsRoot] using hh x
end
end FourLines13
open FourLines13 Polynomial
attribute [local instance] FourLines13.prime13 FourLines13.irreducibleH FourLines13.irreducibleL

/-- **Four supersingular three-isogeny kernels above a single invariant at thirteen.**
On E: y²=x³−3x−6 over 𝔽₁₃ there are 14 points, so the trace is 0; the invariant is j=5.
The monic three-division polynomial is x⁴+7x²+2x+10=(x²+5x+8)(x²+8x+11). Both factors are
irreducible. Put r²+5r+8=0 and u²=8+r. Since (8+r)⁸⁴=−1, the second adjunction is quadratic.
The points P=(r,u), Q=(8−r,(10+9r)u) generate nine distinct three-torsion points. Frobenius
sends P to Q and Q to −P and thus has matrix $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$.
The abscissas of P+Q and P−Q are 2+5r and 3+8r. No line is fixed by Frobenius; all four are
fixed by its square. The eight nonzero points are defined first over the quartic extension.

For each line with abscissa x, the short Vélu quotient has coefficients A′=27−30x²,
B′=162+126x−70x³, giving j′=1728·4A′³/(4A′³+27B′²)=5. The modular equation specializes to
Φ₃(5,T)=T⁴+6T³+7T²+7T+1=(T−5)⁴. We use the usual prime-to-characteristic torsion size,
three-division and Vélu formulas for these geometric interpretations.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§6, pp. 236,238–240](https://reneschoof.github.io/ctg.pdf#page=20). The explicit basis determines the fields of the lines and points. -/
public theorem four_supersingular_three_isogeny_kernels_above_a_single_invariant_at_thirteen :
    (1+(Finset.univ.filter (fun z : k×k => z.2^2=z.1^3-3*z.1-6)).card=14) ∧
    h k=(X^2+5*X+8)*(X^2+8*X+11) ∧ Irreducible (X^2+5*X+8 : k[X]) ∧
    Irreducible (X^2+8*X+11 : k[X]) ∧ modular k=(X-5)^4 ∧ (8+r)^84= -1 ∧
    Function.Injective grid ∧ (∀ z,3 • grid z=0 ∧ frob (xy (grid z))=xy (grid (action z))) ∧
    (∀ z : ZMod 3×ZMod 3,z≠0 → action z≠z ∧ action z≠ -z ∧ action (action z)= -z) ∧
    xy (P+Q)=some (2+5*r,(6+2*r)*u) ∧ xy (P-Q)=some (3+8*r,5*r*u) ∧
    (∀ i,quotientJ (fibers i)=5 ∧ 4*(A (fibers i))^3+27*(B (fibers i))^2≠0) := by
  have i1 := irr 5 8 (by decide +kernel); have i2 := irr 8 11 (by decide +kernel)
  refine ⟨by decide +kernel,fac,by simpa only [map_ofNat] using i1,by simpa only [map_ofNat]
    using i2,modfac,by decide +kernel,?_,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact fun i j h => (by decide +kernel : ∀ a b : ZMod 3×ZMod 3,grid a=grid b → a=b) i j h
end MetaMathlibExt
