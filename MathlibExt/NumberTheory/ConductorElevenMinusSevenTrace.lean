/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MinusSevenTrace
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev K := QuadraticAlgebra ℚ (-7) 0
public local instance noRoot : Fact (∀ t : ℚ,t^2≠(-7:ℚ)+0*t) := ⟨by
  intro t; rw [zero_mul,add_zero]; nlinarith [sq_nonneg t]⟩
/-- The Weierstrass model over an arbitrary coefficient ring. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,-1,1,-10,-20⟩
public abbrev E := (W K).toAffine
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private def point (x y : K)
    (h : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : E.Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff x y).mpr h))
/-- A finite residue-curve count, including the identity at infinity. -/
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod p =>
  z.2^2+(W (ZMod p)).a₁*z.1*z.2+(W (ZMod p)).a₃*z.2=z.1^3+(W (ZMod p)).a₂*z.1^2+(W
    (ZMod p)).a₄*z.1+(W (ZMod p)).a₆)).card
/-- Good reduction on torsion at split odd primes in the quadratic field. -/
public def GoodReduction := ∀ (p : ℕ) [NeZero p], p.Prime → 2 < p → (W (ZMod p)).Δ ≠ 0 →
  (∃ z : ZMod p, z ^ 2 = (-7 : ZMod p)
    ∧ z ≠ 0) → ∀ v : E.Point, IsOfFinAddOrder v → addOrderOf v ∣ count p
/-- Gauss-reduced coefficient triples, with the sign convention at each boundary. -/
public def Reduced (D a b c : ℤ) := 0<a ∧ |b|≤a ∧ a≤c ∧ b^2-4*a*c=D ∧ ((|b|=a ∨ a=c) → 0≤b)
private lemma absBound {D a b c : ℤ} (h : Reduced D a b c) : 3*a^2≤ -D := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h; have b2 := (sq_le_sq₀ (abs_nonneg b) ha.le).mpr hb; rw [sq_abs] at b2
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc)]
/-- The point with the sign chosen in the complex calculation. -/
public def P : E.Point := point ⟨(1/2),(-1/2)⟩ ⟨-2,-2⟩ (by decide +kernel)
/-- The conjugate point. -/
public def barP : E.Point := point ⟨(1/2),(1/2)⟩ ⟨-2,2⟩ (by decide +kernel)
/-- A rational point of exact order five. -/
public def cuspidal : E.Point := point ⟨5,0⟩ ⟨5,0⟩ (by decide +kernel)
/-- The difference with the conjugate. -/
public def anti : E.Point := point ⟨(-9/7),0⟩ ⟨(-1/2),(121/98)⟩ (by decide +kernel)
/-- A nonidentity multiple of the quadratic point. -/
public def fiveP : E.Point := point ⟨(-3/4),0⟩ ⟨(-1/2),(-11/8)⟩ (by decide +kernel)
private lemma infiniteOrder (H : GoodReduction) : ¬IsOfFinAddOrder P := by
  intro hv
  have u := H 23 (by decide) (by decide) (by decide +kernel) ⟨4,by decide +kernel,
    by decide +kernel⟩ _ hv
  have v := H 29 (by decide) (by decide) (by decide +kernel) ⟨14,by decide +kernel,
    by decide +kernel⟩ _ hv
  have g := Nat.dvd_gcd (show addOrderOf P ∣ 25 from u) (show addOrderOf P ∣ 30 from v)
  exact (by decide +kernel : 5 • P≠0) (addOrderOf_dvd_iff_nsmul_eq_zero.mp g)
/-- The generator of the integral quadratic order at level eleven. -/
public def M : Matrix (Fin 2) (Fin 2) ℤ := !![-4,-2;11,5]
/-- The CM parameter in the chosen complex embedding of the quadratic field. -/
public def tau : K := ⟨-9/22,1/22⟩
private lemma forms {a b c : ℤ} : Reduced (-7) a b c ↔ a=1 ∧ b=1 ∧ c=2 := by
  constructor
  · intro h; have bd := absBound h; obtain ⟨ha,hb,hc,eq,bc⟩ := h
    have aa : a=1 := by
      by_contra hn; have z : 0≤a-2 := by omega
      nlinarith [mul_nonneg z (show 0≤a+2 by omega)]
    subst a; rw [abs_le] at hb; obtain ⟨h1,h2⟩ := hb; interval_cases b <;> simp_all <;> omega
  · rintro ⟨rfl,rfl,rfl⟩; unfold Reduced; decide +kernel
private lemma embeds (a b c d : ℤ) : a • (1:Matrix (Fin 2) (Fin 2) ℤ)+b • M=c • 1+d • M → a=c ∧
    b=d := by
  intro h; have l := congrFun (congrFun h 0) 1; have r := congrFun (congrFun h 0) 0
  change a*0+b*(-2)=c*0+d*(-2) at l
  change a*1+b*(-4)=c*1+d*(-4) at r; omega
end
end MinusSevenTrace
open MinusSevenTrace
attribute [local instance] MinusSevenTrace.noRoot

/-- **A Heegner point of discriminant minus seven and its two traces at level eleven.**
On E: y²+y=x³−x²−10x−20, write s²=−7 and P=((1−s)/2,−2−2s). The order of discriminant −7
embeds at level 11 via the generator $M=\begin{pmatrix}-4&-2\\11&5\end{pmatrix}$ with
M²−M+2I=0. Its fixed point in the upper half-plane is (−9+s)/22, with associated quadratic
form 11u²+9uv+2v². The sole reduced form of discriminant −7 is u²+uv+2v²; 11 splits.

With T=(5,5), the sum of P and its conjugate is 2T=(16,−61), of exact order five. Their
difference is (−9/7,(−49+121s)/98). The abscissa of 5P is −3/4, so 5P is not the identity.
At the split good primes 23 and 29 the reduced curves have 25 and 30 points. The standard
injection on torsion thus gives infinite order for P, and also for the difference.

Source: H. Darmon, *Rational points on modular elliptic curves*,
[§3.3, pp. 34–35](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=44). The analytic comparison gives the coordinates to 35 decimal
digits; it is an input to the interpretation, not a proof of equality with a modular integral. -/
public theorem a_heegner_point_of_discriminant_minus_seven_and_its_two_traces_at_level_eleven :
    M^2-M+2 • (1:Matrix (Fin 2) (Fin 2) ℤ)=0 ∧ (∀ a b c d : ℤ,a • (1:Matrix (Fin 2)
      (Fin 2) ℤ)+b • M=c • 1+d • M → a=c ∧ b=d) ∧
    (11*tau+5)*tau= -4*tau-2 ∧ 11*tau+5≠0 ∧ (∀ a b c,Reduced (-7) a b c ↔ a=1 ∧ b=1 ∧ c=2) ∧
    gaussClassNumber (-7)=1 ∧ (∃ z : ZMod 11,z^2= -7 ∧ z≠0) ∧ P+barP=2 • cuspidal ∧
      addOrderOf (P+barP)=5 ∧ P-barP=anti ∧ 5 • P=fiveP ∧
    count 23=25 ∧ count 29=30 ∧ (GoodReduction → ¬IsOfFinAddOrder P ∧ ¬IsOfFinAddOrder anti) := by
  have rt : P+barP=2 • cuspidal := by decide +kernel
  have order : addOrderOf (P+barP)=5 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; apply addOrderOf_eq_prime <;> decide +kernel
  refine ⟨by decide +kernel,embeds,by decide +kernel,by decide +kernel,fun _ _ _ => forms,
    by decide +kernel,by decide +kernel,rt,order,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
  intro H; have inf := infiniteOrder H; refine ⟨inf,?_⟩; intro h
  have tr : IsOfFinAddOrder (P+barP) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5,by decide,
    by decide +kernel⟩
  have e : anti+(P+barP)=2 • P := by rw [←show P-barP=anti by decide +kernel,two_nsmul]; abel
  have sum := h.add tr; rw [e] at sum
  obtain ⟨n,hn,eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp sum; apply inf
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2*n,by omega,by rw [mul_nsmul,eq]⟩
end MetaMathlibExt
