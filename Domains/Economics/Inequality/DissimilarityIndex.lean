/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.PosPart

/-!
# The dissimilarity index is a total-variation distance

For two groups with nonnegative real counts over a finite set of areas and strictly positive
respective totals, normalize each group's counts by its total. Half the sum of absolute
share differences equals the largest absolute difference in mass over all subsets of areas.
The areas where the first group's share strictly exceeds the second's attain the maximum.
The index lies in `[0, 1]`, is zero exactly for equal share functions, and is one exactly
when the groups have disjoint supports. This does not formalize an interpretation in terms
of moving members between areas.

## References

* ATLAS roadmap, “The dissimilarity index is a total-variation distance”, opening paragraph.
  The finite identity is derived directly from the definitions.
-/

public section

namespace MathlibExt.Economics.Inequality

open Finset

open Classical in
/-- **The dissimilarity index is a total-variation distance.** For nonnegative real counts
$a_i$ and $b_i$ on a finite set of areas, suppose $A = \sum_i a_i$ and $B = \sum_i b_i$ are both
strictly positive, so neither normalization involves division by zero. Let $p_i = a_i/A$,
$q_i = b_i/B$ and $D = \tfrac12\sum_i |p_i - q_i|$. Then $D$ is the maximum of
$|\sum_{i \in E} p_i - \sum_{i \in E} q_i|$ over all subsets $E$, including the empty subset,
and the subset $\{i : q_i < p_i\}$ attains it (ties are excluded). Moreover $0 \le D \le 1$,
$D = 0$ iff $p = q$, and $D = 1$ iff for every area $i$ at least one of $a_i$ and $b_i$ is zero.

Source: ATLAS roadmap, “The dissimilarity index is a total-variation distance”,
opening paragraph. -/
theorem dissimilarity_eq_totalVariation {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    let p : ι → ℝ := fun i ↦ a i / ∑ j, a j
    let q : ι → ℝ := fun i ↦ b i / ∑ j, b j
    let D := (∑ i, |p i - q i|) / 2
    let P := univ.filter (fun i ↦ q i < p i)
    IsGreatest (Set.range (fun E : Finset ι ↦ |(∑ i ∈ E, p i) - ∑ i ∈ E, q i|)) D ∧
      |(∑ i ∈ P, p i) - ∑ i ∈ P, q i| = D ∧ 0 ≤ D ∧ D ≤ 1 ∧
      (D = 0 ↔ p = q) ∧ (D = 1 ↔ ∀ i, a i = 0 ∨ b i = 0) := by
  intro p q D P
  have hp₀ (i : ι) : 0 ≤ p i := div_nonneg (ha i) hA.le
  have hq₀ (i : ι) : 0 ≤ q i := div_nonneg (hb i) hB.le
  have hp : ∑ i, p i = 1 := by
    dsimp only [p]
    rw [← sum_div, div_self hA.ne']
  have hq : ∑ i, q i = 1 := by
    dsimp only [q]
    rw [← sum_div, div_self hB.ne']
  -- With zero total signed difference, the positive part sums to half the absolute sum.
  have hpos : (∑ i, (p i - q i)⁺) = D := by
    have h := sum_congr (s₁ := (univ : Finset ι)) rfl
      (fun i _ ↦ abs_add_eq_two_nsmul_posPart (p i - q i))
    rw [sum_add_distrib, sum_sub_distrib, hp, hq, sub_self, add_zero] at h
    change (∑ i, (p i - q i)⁺) = (∑ i, |p i - q i|) / 2
    apply (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).2
    simpa only [two_nsmul, sum_add_distrib, mul_two] using h.symm
  have hnonneg : 0 ≤ D := (sum_nonneg fun i _ ↦ posPart_nonneg (p i - q i)).trans_eq hpos
  have hupper (E : Finset ι) : (∑ i ∈ E, p i) - ∑ i ∈ E, q i ≤ D := calc
    _ = ∑ i ∈ E, (p i - q i) := by rw [sum_sub_distrib]
    _ ≤ ∑ i ∈ E, (p i - q i)⁺ := sum_le_sum fun i _ ↦ le_posPart (p i - q i)
    _ ≤ ∑ i, (p i - q i)⁺ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ E) fun i _ _ ↦ posPart_nonneg (p i - q i)
    _ = D := hpos
  have hbound (E : Finset ι) : |(∑ i ∈ E, p i) - ∑ i ∈ E, q i| ≤ D := by
    have hcompl : ((∑ i ∈ E, p i) - ∑ i ∈ E, q i) +
        ((∑ i ∈ Eᶜ, p i) - ∑ i ∈ Eᶜ, q i) = 0 := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_add_sum_compl,
        sum_sub_distrib, hp, hq, sub_self]
    exact abs_le.mpr ⟨(neg_le_neg (hupper Eᶜ)).trans_eq
      (eq_neg_of_add_eq_zero_left hcompl).symm, hupper E⟩
  have hattain : |(∑ i ∈ P, p i) - ∑ i ∈ P, q i| = D := by
    have hfilter : (∑ i ∈ P, (p i - q i)) = ∑ i, (p i - q i)⁺ := by
      dsimp only [P]
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : q i < p i
      · rw [ite_eq_left hi, posPart_eq_self.mpr (sub_nonneg.mpr hi.le)]
      · rw [ite_eq_right hi, posPart_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hi))]
    rw [← sum_sub_distrib, hfilter, hpos, abs_of_nonneg hnonneg]
  have hmin₀ (i : ι) : 0 ≤ min (p i) (q i) := le_min (hp₀ i) (hq₀ i)
  have hoverlap : (∑ i, min (p i) (q i)) = 1 - D := calc
    _ = ∑ i, (p i - (p i - q i)⁺) :=
      sum_congr rfl fun i _ ↦ inf_eq_sub_posPart_sub (p i) (q i)
    _ = 1 - D := by rw [sum_sub_distrib, hp, hpos]
  refine ⟨⟨⟨P, hattain⟩, ?_⟩, hattain, hnonneg, ?_, ?_, ?_⟩
  · rintro _ ⟨E, rfl⟩
    exact hbound E
  · exact sub_nonneg.mp ((sum_nonneg fun i _ ↦ hmin₀ i).trans_eq hoverlap)
  · constructor
    · intro h
      funext i
      have hi := hbound {i}
      rw [h, sum_singleton, sum_singleton] at hi
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
    · intro h
      simp [D, h]
  · rw [eq_comm (a := D) (b := 1), ← sub_eq_zero, ← hoverlap,
      sum_eq_zero_iff_of_nonneg (fun i _ ↦ hmin₀ i)]
    simp only [mem_univ, true_implies]
    refine forall_congr' fun i ↦ ?_
    have hpi : p i = 0 ↔ a i = 0 := by simp [p, hA.ne']
    have hqi : q i = 0 ↔ b i = 0 := by simp [q, hB.ne']
    rw [← hpi, ← hqi]
    constructor
    · intro h
      rcases min_eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · rw [h, min_eq_left (hq₀ i)]
      · rw [h, min_eq_right (hp₀ i)]

end MathlibExt.Economics.Inequality
