/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Selective disclosure inside a recommendation cell -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RecommendationTailTest

open Finset

/-- **Disclosure with a minimum cell mass.** Given a recommendation, let $p_i≥0$ be its
state masses and $g_i$ the utility gain of one fixed deviation. A message may retain any
mass between zero and $p_i$ in each state, but its total mass must be at least $r>0$.
The gain conditional on that message is its mass-weighted gain divided by its total mass.
Masses may be unnormalized if the threshold uses the same units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, p. 143, give
conditional obedience and its mass-weighted inequalities. The disclosure model is defined here. -/
def Allowed {I : Type*} [Fintype I] (p : I → ℝ) (r : ℝ) (x : I → ℝ) :=
  (∀ i, x i ∈ Set.Icc 0 (p i)) ∧ r ≤ ∑ i, x i

/-- **A cutoff exists even at ties.** For a positive threshold $r$ no greater than total
state mass, some observed gain $c$ has strictly-above mass at most $r$ and at-or-above mass
at least $r$. This includes a cell with zero-mass states, identical gains, or $r$ equal to
the mass of the entire recommendation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, p. 143, weights deviations by
state mass. The finite disclosure cutoff is proved here. -/
theorem cutoff {I : Type*} [Fintype I] [Nonempty I] (p g : I → ℝ) (r : ℝ)
    (pos : 0 < r) (fit : r ≤ ∑ i, p i) : ∃ j,
    (∑ i, if g j < g i then p i else 0) ≤ r ∧ r ≤ ∑ i, if g j ≤ g i then p i else 0 := by
  classical
  let mass := fun c => ∑ i, if c ≤ g i then p i else 0
  obtain ⟨l, _, lo⟩ := exists_min_image univ g univ_nonempty
  have low : mass (g l) = ∑ i, p i := by
    dsimp [mass]; apply sum_congr rfl; intro i _; rw [ite_eq_left (lo i (mem_univ _))]
  let S := univ.filter (fun i => r ≤ mass (g i))
  have lm : l ∈ S := mem_filter.mpr ⟨mem_univ _, low ▸ fit⟩
  obtain ⟨j, mem, top⟩ := exists_max_image S g ⟨l, lm⟩
  refine ⟨j, ?_, (mem_filter.mp mem).2⟩
  let T := univ.filter (fun i => g j < g i)
  by_cases ne : T.Nonempty
  · obtain ⟨k, km, minimal⟩ := exists_min_image T g ne
    have eq (i) : g j < g i ↔ g k ≤ g i := ⟨fun h => minimal i (mem_filter.mpr ⟨mem_univ _, h⟩),
      fun h => ((mem_filter.mp km).2).trans_le h⟩
    simp_rw [eq]; by_contra! gt; have m : k ∈ S := mem_filter.mpr ⟨mem_univ _, gt.le⟩
    exact (not_lt_of_ge (top k m)) (mem_filter.mp km).2
  · have no (i) : ¬g j < g i := fun h => ne ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simpa [no] using pos.le

/-- **Exact largest gain after disclosure.** At a cutoff $c$ with the preceding mass bounds,
the largest conditional gain over all allowed messages is $c+\sum_i p_i\max(0,g_i-c)/r$.
It is attained by taking all mass above $c$, no mass below it and enough of the tied mass
to reach exactly $r$. Thus every permitted disclosure preserves obedience to this deviation
precisely when the displayed bound is nonpositive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3, p. 143, tests conditional gain.
The worst-disclosure formula and attainment are proved here. -/
theorem worst {I : Type*} [Fintype I] (p g : I → ℝ) (r c : ℝ) (np : ∀ i, 0 ≤ p i) (pos : 0 < r) :
    let A := ∑ i, if c < g i then p i else 0; let B := ∑ i, if c=g i then p i else 0
    A ≤ r → r ≤ A + B → let G := ∑ i, p i * max 0 (g i - c); let H := c + G / r
    IsGreatest {v : ℝ | ∃ x, Allowed p r x ∧ v=(∑ i, x i * g i) / (∑ i, x i)} H := by
  intro A B low high G H
  let t := if B=0 then 0 else (r - A) / B
  have nn : 0 ≤ B := sum_nonneg fun i _ => by split_ifs <;> simp [np]
  have frac : 0 ≤ t ∧ t ≤ 1 ∧ t * B=r - A := by
    dsimp [t]; split_ifs with z
    · simp [z] at *; linarith
    · have pb : 0 < B := lt_of_le_of_ne nn (Ne.symm z)
      exact ⟨div_nonneg (sub_nonneg.mpr low) nn, (div_le_one pb).2 (by linarith),
        div_mul_cancel₀ _ z⟩
  let x := fun i => (if c < g i then p i else 0) + t * (if c=g i then p i else 0)
  have box (i) : x i ∈ Set.Icc 0 (p i) := by
    rcases lt_trichotomy c (g i) with l|eq|h
    · simp [x, l, l.ne, Set.mem_Icc, np]
    · simp only [x, eq, lt_irrefl, ite_false, ite_true, zero_add, Set.mem_Icc]
      exact ⟨mul_nonneg frac.1 (np i), by nlinarith [mul_nonneg (sub_nonneg.mpr frac.2.1) (np i)]⟩
    · simp [x, h.not_gt, h.ne', Set.mem_Icc, np]
  have mass : (∑ i, x i)=r := by
    dsimp [x]; rw [sum_add_distrib,← mul_sum]; change A + t * B=r; linarith [frac.2.2]
  have eq (i) : x i * g i = c * x i + p i * max 0 (g i - c) := by
    rcases lt_trichotomy c (g i) with l|eq|h
    · simp [x, l, l.ne, max_eq_right (sub_nonneg.mpr l.le)]; ring
    · simp [x, eq]; ring
    · simp [x, h.not_gt, h.ne', max_eq_left (sub_nonpos.mpr h.le)]
  refine ⟨⟨x,⟨box, mass.ge⟩, ?_⟩, ?_⟩
  · simp_rw [eq]; rw [sum_add_distrib,← mul_sum, mass]; change c + G / r=(c * r + G) / r; field_simp
  · rintro _ ⟨y, allow, rfl⟩; let M := ∑ i, y i; have pm : 0 < M := pos.trans_le allow.2
    apply (div_le_iff₀ pm).2
    have point (i) : y i * g i ≤ c * y i + p i * max 0 (g i - c) := by
      rcases le_total (g i) c with le|le
      · rw [max_eq_left (sub_nonpos.mpr le)]; nlinarith [mul_le_mul_of_nonneg_left le (allow.1 i).1]
      · rw [max_eq_right (sub_nonneg.mpr le)]
        nlinarith [mul_le_mul_of_nonneg_right (allow.1 i).2 (sub_nonneg.mpr le)]
    have total := sum_le_sum (s := univ) fun i _ => point i
    rw [sum_add_distrib,← mul_sum] at total; change _ ≤ c * M + G at total
    have gpos : 0 ≤ G := sum_nonneg fun i _ => mul_nonneg (np i) (le_max_left ..)
    have big := mul_le_mul_of_nonneg_left allow.2 (div_nonneg gpos pos.le)
    change _ ≤ (c + G / r) * M; change G / r * r ≤ G / r * M at big
    rw [div_mul_cancel₀ _ pos.ne'] at big; linarith

end MathlibExt.GameTheory.RecommendationTailTest
