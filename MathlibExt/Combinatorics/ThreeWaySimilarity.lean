/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-way similarity of finite feature profiles

The Czekanowski score compares count profiles; the Sørensen score compares finite feature sets.
Without a common feature, both scores are bounded by three quarters. A triple of sets with
nonempty union attains the bound if every feature in the union occurs in exactly two sets.

These are the finite similarity formulas of Weighill and Jacobson, *PLOS Computational Biology*
11 (2015), e1004079, equations (6)–(9), Lemma 1, and Theorems 1–2.
-/

open scoped BigOperators

@[expose] public section

namespace ThreeWaySimilarity

/-- **Three-way Czekanowski index.** For three nonnegative integer count profiles on a finite
feature set, subtract the triple overlap from the sum of the pairwise overlaps. Multiply the
result by three halves and divide by the total count. An overlap at one feature is the minimum
of its counts; the score is zero when the total count is zero.

Source: Weighill and Jacobson, *PLOS Computational Biology* 11 (2015), e1004079, Eq. (9). -/
def czekanowski {ι : Type*} [Fintype ι] (x y z : ι → ℕ) : ℚ :=
  (3 / 2) * (∑ i, ((min (x i) (y i) : ℚ) + (min (x i) (z i) : ℚ) +
    (min (y i) (z i) : ℚ) - (min (min (x i) (y i)) (z i) : ℚ))) /
      (∑ i, ((x i : ℚ) + (y i : ℚ) + (z i : ℚ)))

/-- **Three-way Sørensen index.** Multiply the sum of the three pairwise intersection sizes
minus the triple intersection size by three halves, and divide by the sum of the three set
sizes. The score is zero for three empty sets.

Source: Weighill and Jacobson, Eq. (6). -/
def sorensen {α : Type*} [DecidableEq α] (a b c : Finset α) : ℚ :=
  (3 / 2) * ((a ∩ b).card + (a ∩ c).card + ((b ∩ c).card : ℚ) - ((a ∩ b) ∩ c).card) /
    (a.card + b.card + (c.card : ℚ))

/-- **Overlap at one feature.** The sum of the overlaps of `a` with `b` and with `c`, minus the
triple overlap, is at most `a`, even for integer inputs.

Source: Weighill and Jacobson, Lemma 1. -/
theorem min_add_min_sub_min_le (a b c : ℤ) :
    min a b + min a c - min (min a b) c ≤ a := by
  omega

/-- **The three-quarters bound for count profiles.** If the total triple overlap is zero, three
nonnegative integer count profiles have Czekanowski score at most three quarters. In particular,
a higher score requires a feature present in all three profiles.

Source: Weighill and Jacobson, Theorem 2. -/
theorem czekanowski_le_three_quarters {ι : Type*} [Fintype ι] (x y z : ι → ℕ)
    (h : ∑ i, min (min (x i) (y i)) (z i) = 0) : czekanowski x y z ≤ 3 / 4 := by
  have hzero (i : ι) : min (min (x i) (y i)) (z i) = 0 :=
    Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  have hterm (i : ι) :
      (2 : ℚ) * ((min (x i) (y i) : ℚ) + (min (x i) (z i) : ℚ) +
        (min (y i) (z i) : ℚ) - (min (min (x i) (y i)) (z i) : ℚ)) ≤
        (x i : ℚ) + (y i : ℚ) + (z i : ℚ) := by
    have hn : 2 * (min (x i) (y i) + min (x i) (z i) + min (y i) (z i)) ≤
        x i + y i + z i := by
      have hi := hzero i
      omega
    have hc : (min (min (x i) (y i)) (z i) : ℚ) = 0 := by
      exact_mod_cast hzero i
    rw [hc, sub_zero]
    exact_mod_cast hn
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [← Finset.mul_sum] at hs
  have hden : 0 ≤ ∑ i, ((x i : ℚ) + (y i : ℚ) + (z i : ℚ)) :=
    Finset.sum_nonneg fun i _ => by positivity
  rcases hden.eq_or_lt with hz | hp
  · rw [czekanowski, ← hz, div_zero]
    norm_num
  · rw [czekanowski, div_le_iff₀ hp]
    linarith only [hs]

private def pairSupport {α : Type*} [DecidableEq α] (a b c : Finset α) : Finset α :=
  (a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c)

private theorem pairSupport_subset {α : Type*} [DecidableEq α] (a b c : Finset α) :
    pairSupport a b c ⊆ a ∪ b ∪ c := by
  intro i hi
  simp only [pairSupport, Finset.mem_union, Finset.mem_inter] at hi ⊢
  tauto

private theorem pairSupport_card {α : Type*} [DecidableEq α] (a b c : Finset α)
    (h : (a ∩ b) ∩ c = ∅) :
    (pairSupport a b c).card = (a ∩ b).card + (a ∩ c).card + (b ∩ c).card := by
  have noThree (i : α) : ¬ (i ∈ a ∧ i ∈ b ∧ i ∈ c) := by
    rintro ⟨ha, hb, hc⟩
    have hi := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩
    simp only [h, Finset.notMem_empty] at hi
  have habac : Disjoint (a ∩ b) (a ∩ c) := by
    rw [Finset.disjoint_left]
    intro i
    have hn := noThree i
    simp only [Finset.mem_inter]
    tauto
  have habacbc : Disjoint ((a ∩ b) ∪ (a ∩ c)) (b ∩ c) := by
    rw [Finset.disjoint_left]
    intro i
    have hn := noThree i
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [pairSupport, Finset.card_union_of_disjoint habacbc, Finset.card_union_of_disjoint habac]

private theorem pairSupport_card_add_union_card {α : Type*} [DecidableEq α] (a b c : Finset α)
    (h : (a ∩ b) ∩ c = ∅) :
    (pairSupport a b c).card + (a ∪ b ∪ c).card = a.card + b.card + c.card := by
  have hd : Disjoint (a ∩ c) (b ∩ c) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have ha := (Finset.mem_inter.mp hi).1
    have ⟨hb, hc⟩ := Finset.mem_inter.mp hj
    have hi' := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩
    simp only [h, Finset.notMem_empty] at hi'
  have hab := Finset.card_union_add_card_inter a b
  have hc := Finset.card_union_add_card_inter (a ∪ b) c
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hd] at hc
  rw [pairSupport_card a b c h]
  omega

private theorem sorensen_eq_pairSupport_ratio {α : Type*} [DecidableEq α] (a b c : Finset α)
    (h : (a ∩ b) ∩ c = ∅) : sorensen a b c =
      (3 / 2) * ((pairSupport a b c).card : ℚ) /
        (((pairSupport a b c).card : ℚ) + ((a ∪ b ∪ c).card : ℚ)) := by
  have hs := congrArg (fun n : ℕ => (n : ℚ)) (pairSupport_card a b c h)
  have ht := congrArg (fun n : ℕ => (n : ℚ)) (pairSupport_card_add_union_card a b c h)
  push_cast at hs ht
  unfold sorensen
  rw [h, Finset.card_empty, Nat.cast_zero, sub_zero, ← hs, ← ht]

/-- **The three-quarters bound for finite sets.** When three sets have no common feature,
their three-way Sørensen score is at most three quarters.

Source: Weighill and Jacobson, Theorem 1. -/
theorem sorensen_le_three_quarters {α : Type*} [DecidableEq α] (a b c : Finset α)
    (h : (a ∩ b) ∩ c = ∅) : sorensen a b c ≤ 3 / 4 := by
  have hcard : ((pairSupport a b c).card : ℚ) ≤ ((a ∪ b ∪ c).card : ℚ) := by
    exact_mod_cast Finset.card_le_card (pairSupport_subset a b c)
  rw [sorensen_eq_pairSupport_ratio a b c h]
  have hden : 0 ≤ ((pairSupport a b c).card : ℚ) + ((a ∪ b ∪ c).card : ℚ) := by positivity
  rcases hden.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    norm_num
  · rw [div_le_iff₀ hp]
    linarith only [hcard]

/-- **Equality at three quarters for finite sets.** With no feature in all three sets, the
three-way Sørensen score equals three quarters exactly when the union is nonempty and every
feature of the union belongs to two sets. The nonempty condition excludes the all-empty score. -/
theorem sorensen_eq_three_quarters_iff {α : Type*} [DecidableEq α] (a b c : Finset α)
    (h : (a ∩ b) ∩ c = ∅) : sorensen a b c = 3 / 4 ↔
      (a ∪ b ∪ c).Nonempty ∧ ∀ i ∈ a ∪ b ∪ c,
        (i ∈ a ∧ i ∈ b) ∨ (i ∈ a ∧ i ∈ c) ∨ (i ∈ b ∧ i ∈ c) := by
  rw [sorensen_eq_pairSupport_ratio a b c h]
  have hsub := pairSupport_subset a b c
  have hnonneg : 0 ≤ ((pairSupport a b c).card : ℚ) := by positivity
  constructor
  · intro heq
    have hu : (a ∪ b ∪ c).Nonempty := by
      by_contra hn
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
      have hpempty : pairSupport a b c = ∅ := Finset.subset_empty.mp (hempty ▸ hsub)
      norm_num [hempty, hpempty] at heq
    have hu' : (0 : ℚ) < ((a ∪ b ∪ c).card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hu
    have hp : 0 < ((pairSupport a b c).card : ℚ) + ((a ∪ b ∪ c).card : ℚ) :=
      add_pos_of_nonneg_of_pos hnonneg hu'
    have hcards : ((a ∪ b ∪ c).card : ℚ) ≤ ((pairSupport a b c).card : ℚ) := by
      rw [div_eq_iff hp.ne'] at heq
      linarith only [heq]
    have hs : pairSupport a b c = a ∪ b ∪ c :=
      Finset.eq_of_subset_of_card_le hsub (by exact_mod_cast hcards)
    refine ⟨hu, fun i hi => ?_⟩
    have hi' : i ∈ pairSupport a b c := hs.symm ▸ hi
    simp only [pairSupport, Finset.mem_union, Finset.mem_inter] at hi'
    tauto
  · rintro ⟨hu, hpair⟩
    have hs : pairSupport a b c = a ∪ b ∪ c := by
      refine Finset.Subset.antisymm hsub fun i hi => ?_
      have hi' := hpair i hi
      simp only [pairSupport, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [hs]
    have hu' : (0 : ℚ) < ((a ∪ b ∪ c).card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hu
    rw [div_eq_iff (add_pos hu' hu').ne']
    linarith only []

private def indicator {α : Type*} [DecidableEq α] (a : Finset α) (i : α) : ℕ :=
  if i ∈ a then 1 else 0

private theorem min_indicator {α : Type*} [DecidableEq α] (a b : Finset α) (i : α) :
    min (indicator a i) (indicator b i) = indicator (a ∩ b) i := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [indicator, Finset.mem_inter, ha, hb]

private theorem sum_indicator {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α) :
    (∑ i, (indicator a i : ℚ)) = a.card := by
  simp only [indicator, apply_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_filter (fun i => i ∈ a) (fun _ => (1 : ℚ)),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

/-- **The three-way Sørensen score is the binary Czekanowski score.** Over a finite feature
universe, the Czekanowski score applied to the three membership indicators agrees with the
Sørensen score of the sets, including when all three are empty.

Source: Weighill and Jacobson, Eqs. (6)–(7). -/
theorem sorensen_eq_czekanowski {α : Type*} [Fintype α] [DecidableEq α] (a b c : Finset α) :
    sorensen a b c = czekanowski (fun i => if i ∈ a then 1 else 0)
      (fun i => if i ∈ b then 1 else 0) (fun i => if i ∈ c then 1 else 0) := by
  change sorensen a b c = czekanowski (indicator a) (indicator b) (indicator c)
  simp only [sorensen, czekanowski, ← Nat.cast_min, min_indicator, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_indicator]

end ThreeWaySimilarity
