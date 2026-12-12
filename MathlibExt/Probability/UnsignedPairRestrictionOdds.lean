/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unsigned bias after restriction to a pair of labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares laws
by event probabilities. The pair-conditioned readouts, reciprocal ambiguity and third-label
calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedPairRestrictionOdds

/-- **Unsigned bias of a label law restricted to two labels.** Double the absolute
difference between either conditional label probability and one half. This removes both
the scale of the starting weights and the name of the favored label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares event
probabilities for finite laws. The unsigned pair restriction is defined here. -/
noncomputable def bias (x y : ℝ) := |(x-y)/(x+y)|

/-- **All pair biases specify a positive profile up to scaling or reciprocal scaling.**
Use strictly positive label weights and include every pair. Matching the unsigned
conditional biases permits one common scale or a scaled reciprocal, not a separate choice
on each pair. A further labeled middle share on three positive weights agrees with that of
their reciprocals exactly when the square of the middle weight equals the outer product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan defines
statistical difference by event tests. The global ambiguity and three-label resolution criterion
are proved here. -/
theorem fibers {I : Type*} (o : I) (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ((∀ i j,bias (p i) (p j)=bias (q i) (q j)) ↔
      (∃ c : ℝ,0 < c ∧ ∀ i,q i=c*p i) ∨ (∃ c : ℝ,0 < c ∧ ∀ i,q i=c/p i)) ∧
      (∀ x y z : ℝ,0 < x → 0 < y → 0 < z →
        (y/(x+y+z)=y⁻¹/(x⁻¹+y⁻¹+z⁻¹) ↔ y^2=x*z)) := by
  let A := fun i ↦ q i/p i; let B := fun i ↦ q i*p i
  have pair i j : bias (p i) (p j)=bias (q i) (q j) ↔ A i=A j ∨ B i=B j := by
    dsimp only [bias,A,B]; rw [abs_eq_abs,div_eq_div_iff (hp i).ne' (hp j).ne']
    have u := (add_pos (hp i) (hp j)).ne'; have v := (add_pos (hq i) (hq j)).ne'
    rw [div_eq_div_iff u v,← neg_div,div_eq_div_iff u v]; constructor
    · rintro (e|e)
      · left; linear_combination -e/2
      · right; linear_combination e/2
    · rintro (e|e)
      · left; linear_combination -2*e
      · right; linear_combination 2*e
  constructor
  · constructor
    · intro obs; by_cases flat : ∀ i,A i=A o
      · left; exact ⟨A o,div_pos (hq o) (hp o),fun i ↦ (div_eq_iff (hp i).ne').mp (flat i)⟩
      · push Not at flat; obtain ⟨k,ne⟩ := flat
        have ko := ((pair k o).mp (obs k o)).resolve_left ne
        refine Or.inr ⟨B o,mul_pos (hq o) (hp o),?_⟩; intro i; apply (eq_div_iff (hp i).ne').mpr
        change B i=B o; rcases (pair i o).mp (obs i o) with a|b
        · exact (((pair i k).mp (obs i k)).resolve_left (fun e ↦ ne (e.symm.trans a))).trans ko
        · exact b
    · rintro (⟨c,_,h⟩|⟨c,_,h⟩) i j <;> apply (pair i j).mpr
      · left; dsimp [A]; rw [h,h]; field_simp [(hp i).ne',(hp j).ne']
      · right; dsimp [B]; rw [h,h]; field_simp [(hp i).ne',(hp j).ne']
  · intro x y z px py pz
    have s := (add_pos (add_pos px py) pz).ne'
    have t := (add_pos (add_pos (inv_pos.mpr px) (inv_pos.mpr py)) (inv_pos.mpr pz)).ne'
    rw [div_eq_div_iff s t]; constructor
    · intro e; field_simp [px.ne',py.ne',pz.ne'] at e
      apply mul_right_cancel₀ (add_pos px pz).ne'; linear_combination e
    · intro e; field_simp [px.ne',py.ne',pz.ne']; linear_combination (x+z)*e

end MathlibExt.Probability.UnsignedPairRestrictionOdds
