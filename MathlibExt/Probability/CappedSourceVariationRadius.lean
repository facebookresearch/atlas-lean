/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Statistical distance to atom caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. Vadhan defines statistical
distance and a min-entropy source by a uniform atom cap. The exact projection cost, nonuniform
caps and minimizer characterization are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CappedSourceVariationRadius
open Finset
variable {I : Type*} [Fintype I]

/-- **Mass moved from a probability vector.** Add the positive coordinatewise losses. For
normalized finite laws this is statistical distance; the formula also applies to arbitrary
real vectors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. The book uses the
half-norm formula. The positive-loss notation used here is local. -/
noncomputable def moved (p q : I → ℝ) := ∑ i, max (p i-q i) 0

/-- **Clip and refill.** Truncate at each cap, then distribute removed mass in proportion to
remaining capacity. If all capacities are tight already, the denominator can be zero and
real division by zero contributes zero. The feasibility theorem specifies when this gives a law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. The construction for
possibly unequal caps is derived here, not a construction in the source. -/
noncomputable def refill (p c : I → ℝ) (i : I) := min (p i) (c i) +
  moved p c / moved c p * max (c i-p i) 0

/-- **Sharp distance and all equality cases.** For a normalized nonnegative law on a finite
space and nonnegative caps of total at least one, the least statistical distance to a capped
law is the original mass in excess of the caps. The displayed refill attains it. A feasible
law attains it precisely when it saturates every exceeded cap and takes no mass away from
any other coordinate. No common cap, divisibility, or positivity of individual atoms is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. Definition 6.9 gives the
uniform atom constraint for min-entropy. This projection and its equality cases are derived here.
-/
theorem projection (p c : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, 0 ≤ c i)
    (h1 : ∑ i, p i = 1) (hcap : 1 ≤ ∑ i, c i) :
    let feasible := fun q : I → ℝ ↦ (∀ i, 0 ≤ q i ∧ q i ≤ c i) ∧ ∑ i, q i = 1
    feasible (refill p c) ∧ moved p (refill p c) = moved p c ∧
      ∀ q, feasible q → moved p c ≤ moved p q ∧ (moved p q = moved p c ↔
        ∀ i, (c i < p i → q i = c i) ∧ (p i ≤ c i → p i ≤ q i)) := by
  intro feasible
  let a := moved p c; let b := moved c p
  have na : 0 ≤ a := sum_nonneg fun _ _ ↦ le_max_right _ _
  have nb : 0 ≤ b := sum_nonneg fun _ _ ↦ le_max_right _ _
  have sa : (∑ i, min (p i) (c i)) + a = 1 := by
    dsimp [a,moved]; rw [← sum_add_distrib,← h1]; apply sum_congr rfl; intro i _; grind
  have sb : (∑ i, min (p i) (c i)) + b = ∑ i, c i := by
    dsimp [b,moved]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; grind
  have ab : a ≤ b := by linarith
  have r0 : 0 ≤ a/b := div_nonneg na nb
  have r1 : a/b ≤ 1 := div_le_one_of_le₀ ab nb
  have prod : a/b*b = a := by
    by_cases eq : b=0
    · simp [eq]; linarith
    · exact div_mul_cancel₀ a eq
  have bounds i : min (p i) (c i) ≤ refill p c i ∧ refill p c i ≤ c i := by
    change _ ≤ _ + (a/b)*_ ∧ _ + (a/b)*_ ≤ _
    have l := mul_nonneg r0 (le_max_right (c i-p i) 0)
    have u := mul_le_mul_of_nonneg_right r1 (le_max_right (c i-p i) 0); grind
  have total : ∑ i, refill p c i = 1 := by
    unfold refill; rw [sum_add_distrib,← mul_sum]; change _ + a/b*b = 1; rw [prod]; exact sa
  have eqv (q : I → ℝ) (h : ∀ i, q i ≤ c i) : moved p c ≤ moved p q ∧
      (moved p q = moved p c ↔ ∀ i, (c i < p i → q i = c i) ∧ (p i ≤ c i → p i ≤ q i)) := by
    have mono i : max (p i-c i) 0 ≤ max (p i-q i) 0 := max_le_max_right 0 (sub_le_sub_left (h i) _)
    refine ⟨sum_le_sum (fun i _ ↦ mono i),?_⟩; constructor
    · intro e
      have z : ∑ i, (max (p i-q i) 0 - max (p i-c i) 0) = 0 := by
        rw [sum_sub_distrib]; exact sub_eq_zero.mpr e
      intro i
      have v := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (mono j))).mp z i (mem_univ i)
      have H := h i; grind
    · intro hq; apply sum_congr rfl; intro i _; have hi := hq i; grind
  refine ⟨⟨fun i ↦ ⟨(le_min (hp i) (hc i)).trans (bounds i).1,(bounds i).2⟩,total⟩,?_,
    fun q h ↦ eqv q fun i ↦ (h.1 i).2⟩
  apply (eqv _ fun i ↦ (bounds i).2).2.mpr; intro i; have h := bounds i; grind

end MathlibExt.Probability.CappedSourceVariationRadius
