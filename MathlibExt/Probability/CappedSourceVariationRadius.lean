/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.MarkovMixing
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
open Finset MathlibExt.Probability.MarkovMixing
variable {I : Type*} [Fintype I]

/-- **One-sided excess of one real vector over another.** For real vectors `p` and `q` on a
finite index type, `moved p q` is the sum over the coordinates of the positive parts
$\max(p_i-q_i,0)$. When `p` and `q` have equal totals it equals `tvDist p q`
(`moved_eq_tvDist`); for a cap vector `q` whose total differs from one it is only the mass of
`p` above `q`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. The book uses the
half-norm formula. The positive-loss notation used here is local. -/
noncomputable def moved (p q : I → ℝ) := ∑ i, max (p i-q i) 0

/-- **One-sided excess equals total variation at equal totals.** For real vectors `p` and `q`
on a finite index type with $\sum_i p_i=\sum_i q_i$, `moved p q` (the sum of the positive
parts of $p_i-q_i$) equals `MarkovMixing.tvDist p q`, that is
$\frac12\sum_i|p_i-q_i|$. No sign or normalization hypothesis is needed. -/
theorem moved_eq_tvDist (p q : I → ℝ) (h : ∑ i, p i = ∑ i, q i) :
    moved p q = tvDist p q := by
  have split : ∑ i, |p i - q i| = moved p q + moved q p := by
    unfold moved; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    rcases le_total (p i) (q i) with hi | hi
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have diff : moved p q - moved q p = 0 := by
    unfold moved; rw [← sum_sub_distrib]
    have e : ∀ i, max (p i - q i) 0 - max (q i - p i) 0 = p i - q i := fun i => by
      rcases le_total (p i) (q i) with hi | hi
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp only [e, sum_sub_distrib, h, sub_self]
  rw [tvDist_eq_sum_abs_sub_div_two, split]; linarith

/-- **Clip and refill.** Truncate at each cap, then distribute removed mass in proportion to
remaining capacity. If all capacities are tight already, the denominator can be zero and
real division by zero contributes zero. The feasibility theorem specifies when this gives a law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. The construction for
possibly unequal caps is derived here, not a construction in the source. -/
noncomputable def refill (p c : I → ℝ) (i : I) := min (p i) (c i) +
  moved p c / moved c p * max (c i-p i) 0

/-- The projection statement with `moved` in place of `tvDist`. -/
private theorem projection_moved (p c : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, 0 ≤ c i)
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

/-- **Sharp distance and all equality cases.** Let `p` be a nonnegative real vector on a
finite index type with total one, and `c` a nonnegative cap vector with total at least one.
Call `q` feasible if $0\le q_i\le c_i$ for every `i` and $\sum_i q_i=1$. Then `refill p c`
is feasible and its total variation distance `tvDist p (refill p c)` from `p` equals the
one-sided excess `moved p c` of `p` over the caps; every feasible `q` has
`moved p c ≤ tvDist p q`, with equality exactly when $q_i=c_i$ whenever $c_i<p_i$ and
$p_i\le q_i$ whenever $p_i\le c_i$. No common cap, divisibility, or positivity of individual
atoms is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. Definition 6.9 gives the
uniform atom constraint for min-entropy. This projection and its equality cases are derived here.
-/
theorem projection (p c : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, 0 ≤ c i)
    (h1 : ∑ i, p i = 1) (hcap : 1 ≤ ∑ i, c i) :
    let feasible := fun q : I → ℝ ↦ (∀ i, 0 ≤ q i ∧ q i ≤ c i) ∧ ∑ i, q i = 1
    feasible (refill p c) ∧ tvDist p (refill p c) = moved p c ∧
      ∀ q, feasible q → moved p c ≤ tvDist p q ∧ (tvDist p q = moved p c ↔
        ∀ i, (c i < p i → q i = c i) ∧ (p i ≤ c i → p i ≤ q i)) := by
  intro feasible
  obtain ⟨hf, hd, hq⟩ := projection_moved p c hp hc h1 hcap
  have bridge (q : I → ℝ) (h : feasible q) : tvDist p q = moved p q :=
    (moved_eq_tvDist p q (h1.trans h.2.symm)).symm
  exact ⟨hf, (bridge _ hf).trans hd, fun q h => by rw [bridge q h]; exact hq q h⟩

end MathlibExt.Probability.CappedSourceVariationRadius
