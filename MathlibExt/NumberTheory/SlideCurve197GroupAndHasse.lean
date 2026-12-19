/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine Polynomial
open scoped BigOperators

/-- Primality of $197$. -/
public instance slide197Prime : Fact (Nat.Prime 197) := ⟨by norm_num⟩
private abbrev F := ZMod 197
/-- The curve $y^2=x^3-4x+6$ over $\mathbb F_{197}$. -/
public def sutherlandSlide197 : WeierstrassCurve (ZMod 197) := ⟨0,0,0,-4,6⟩
private abbrev W := sutherlandSlide197
private instance slide197Elliptic : W.IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel

/-- The generator with abscissa zero and ordinate twenty. -/
public def slide197Generator : sutherlandSlide197.toAffine.Point :=
  .some 0 20 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))

private theorem card197 : Nat.card W.toAffine.Point = 196 := by
  rw [natCard_point_eq_natCard_affineSolutions_add_one]
  let S := {xy : F × F // xy.2^2 = xy.1^3-4*xy.1+6}
  have e : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃ S :=
    Equiv.subtypeEquivRight fun xy ↦ by simp [equation_iff,sutherlandSlide197]; ring_nf
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; decide +kernel

private theorem order197 : addOrderOf slide197Generator = 196 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide +kernel)
  intro p hp hd
  have h : p ∣ 2 ∨ p ∣ 7 := by
    have z : p ∣ (2*7)^2 := hd
    exact hp.dvd_mul.mp (hp.dvd_of_dvd_pow z)
  have hz : p = 2 ∨ p = 7 := by
    rcases h with h|h
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one)
  rcases hz with rfl|rfl <;> decide +kernel

private noncomputable abbrev hPoly : F[X] := W.twoTorsionPolynomial.toPoly ^ (98 : ℕ)
set_option maxRecDepth 4096 in
private theorem hasse197 : W.hasseInvariant 197 = 2 := by
  classical
  change hPoly.coeff 196 = 2
  have hd : hPoly.natDegree<295 := by
    unfold hPoly
    rw [natDegree_pow,Cubic.natDegree_of_a_ne_zero (P := W.twoTorsionPolynomial)
      (by decide : (4 : F) ≠ 0)]; decide
  have proj : (∑ x : Fˣ, hPoly.eval (x:F)) = -(hPoly.coeff 0+hPoly.coeff 196) := by
    simp_rw [eval_eq_sum_range' hd]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,FiniteField.sum_pow_units]
    simp only [ZMod.card,show 197-1 = 196 by decide]
    have pair : ({0,196} : Finset ℕ) ⊆ Finset.range 295 := by decide
    rw [← Finset.sum_sdiff pair]
    have van (i : ℕ) (hi : i∈Finset.range 295 \ {0,196}) : ¬196 ∣ i := by
      simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    rw [Finset.sum_eq_zero (fun i hi ↦ by simp [van i hi])]
    norm_num; ring
  have he (x : F) : hPoly.eval x = (4*x^3-16*x+24)^98 := by
    rw [Polynomial.eval_pow,eval_toPoly_twoTorsionPolynomial]
    have e : 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ = 4*x^3-16*x+24 := by
      change 4*x^3+(0^2+4*0)*x^2+2*(2*(-4)+0*0)*x+(0^2+4*6) = _
      ring
    rw [e]
  have hc : hPoly.coeff 0 = (24:F)^98 := by rw [coeff_zero_eq_eval_zero,he]; ring
  simp_rw [he] at proj
  have hs : (∑ x : Fˣ, (4*(x:F)^3-16*x+24)^98) = (194:F) := by decide +kernel
  rw [hs,hc] at proj; have q : (24:F)^98 = 1 := by decide +kernel
  rw [q] at proj
  have aux : hPoly.coeff 196 = -194-1 := by linear_combination proj
  rw [aux]; decide

/-- **On $y^2=x^3-4x+6$ over $\mathbb F_{197}$, the point $(0,20)$ has order 196; Hasse invariant
2.** The cardinality includes infinity. The generator has full order, and the coefficient agrees
with the Frobenius trace. The point-count formula and the definition of the Hasse invariant are
taken as known.

Source: Andrew Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 1, slide 5,
<https://math.mit.edu/classes/18.783/2017/Lecture1.pdf#page=5>. The slide gives the model and
field; the generator, cardinality and Hasse invariant are calculated here. -/
public theorem slide_curve_197_group_and_hasse :
    Nat.card sutherlandSlide197.toAffine.Point = 196 ∧ addOrderOf slide197Generator = 196 ∧
    AddSubgroup.zmultiples slide197Generator = ⊤ ∧ sutherlandSlide197.toAffine.frobeniusTrace = 2 ∧
    sutherlandSlide197.hasseInvariant 197 = 2 := by
  refine ⟨card197,order197,?_,?_,hasse197⟩
  · apply AddSubgroup.eq_top_of_card_eq; rw [Nat.card_zmultiples,order197,card197]
  · rw [frobeniusTrace_eq,card197,Nat.card_zmod]; decide

end MetaMathlibExt
