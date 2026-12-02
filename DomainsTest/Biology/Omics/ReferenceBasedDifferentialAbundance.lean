/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ReferenceBasedDifferentialAbundance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Reference sets and reference-based null hypotheses on small compositions -/

open Domains.Biology.Omics.ReferenceBasedDifferentialAbundance Finset

/-! ## Two disjoint halves of four components -/

-- `Q₁` is uniform; `Q₂` is proportional to `1` on `{0, 1}` and to `2` on `{2, 3}`.
private noncomputable def halvesQ₁ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
private noncomputable def halvesQ₂ : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]

-- Both halves are reference sets, with factors `3 / 2` and `3 / 4`, and each has `4 / 2`
-- elements.
private theorem halves_isReferenceSet :
    IsReferenceSet halvesQ₁ halvesQ₂ {0, 1} ∧ IsReferenceSet halvesQ₁ halvesQ₂ {2, 3} := by
  refine ⟨⟨3 / 2, by norm_num, ?_⟩, ⟨3 / 4, by norm_num, ?_⟩⟩ <;>
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [halvesQ₁, halvesQ₂]

private theorem halves_card : 2 * #({0, 1} : Finset (Fin 4)) ≤ 4 ∧
    2 * #({2, 3} : Finset (Fin 4)) ≤ 4 := by
  decide

-- Each half declares the components of the other half differential: at component `2`, the null
-- hypothesis holds relative to `{2, 3}` and fails relative to `{0, 1}`, and at component `0` the
-- other way round.
private theorem halves_conflict :
    (ReferenceNull halvesQ₁ halvesQ₂ {2, 3} 2 ∧ ¬ ReferenceNull halvesQ₁ halvesQ₂ {0, 1} 2) ∧
    (ReferenceNull halvesQ₁ halvesQ₂ {0, 1} 0 ∧ ¬ ReferenceNull halvesQ₁ halvesQ₂ {2, 3} 0) := by
  norm_num [ReferenceNull, halvesQ₁, halvesQ₂, sum_pair]

-- The same conflict through the characterization by the factor: relative to `{0, 1}`, with
-- factor `3 / 2`, the null hypothesis at `2` would say `1 / 4 = 3 / 2 * (1 / 3)`.
private theorem halves_conflict_of_scale : ¬ ReferenceNull halvesQ₁ halvesQ₂ {0, 1} 2 := by
  rw [referenceNull_iff_of_scale (b := 3 / 2) (by norm_num)
    (by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> norm_num [halvesQ₁, halvesQ₂])
    (by
      intro j _
      fin_cases j <;> norm_num [halvesQ₁, halvesQ₂])
    (insert_nonempty _ _)]
  norm_num [halvesQ₁, halvesQ₂]

/-! ## The identifiability theorem on concrete data -/

-- Components `0` and `1` have the same ratio in both vectors; measured against them,
-- component `2` is twice as abundant in `Q₁` as in `Q₂`.
private noncomputable def shiftQ₁ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
private noncomputable def shiftQ₂ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

private theorem shift_pos (i : Fin 3) : 0 < shiftQ₁ i + shiftQ₂ i := by
  fin_cases i <;> norm_num [shiftQ₁, shiftQ₂]

private theorem shift_isReferenceSet : IsReferenceSet shiftQ₁ shiftQ₂ {0, 1} :=
  ⟨3 / 4, by norm_num, by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [shiftQ₁, shiftQ₂]⟩

-- The sums over a reference set of more than `3 / 2` components are positive.
private theorem shift_sum_pos :
    0 < ∑ j ∈ ({0, 1} : Finset (Fin 3)), shiftQ₁ j ∧
      0 < ∑ j ∈ ({0, 1} : Finset (Fin 3)), shiftQ₂ j :=
  ((referenceNull_identifiability 3).1 shiftQ₁ shiftQ₂ shift_pos).1 _ shift_isReferenceSet
    (by decide)

-- Every reference set with more than `3 / 2` elements makes component `2` differential, as
-- `{0, 1}` does; so the whole set of components is no reference set.
private theorem shift_not_isReferenceSet_univ : ¬ IsReferenceSet shiftQ₁ shiftQ₂ univ := by
  intro h
  have hnull := ((referenceNull_identifiability 3).1 shiftQ₁ shiftQ₂ shift_pos).2 _ _
    shift_isReferenceSet h (by decide) (by decide) 2
  have hnot : ¬ ReferenceNull shiftQ₁ shiftQ₂ {0, 1} 2 := by
    norm_num [ReferenceNull, shiftQ₁, shiftQ₂, sum_pair]
  have huniv : ReferenceNull shiftQ₁ shiftQ₂ univ 2 := by
    obtain ⟨b, hb, hbu⟩ := h
    exact (referenceNull_iff_of_scale hb hbu (fun j _ ↦ shift_pos j) univ_nonempty 2).2
      (hbu 2 (mem_univ 2))
  exact hnot (hnull.2 huniv)

-- For two components there are positive compositions with two reference sets of one element
-- each whose null hypotheses disagree.
private theorem two_components_conflict :
    ∃ Q₁ Q₂ : Fin 2 → ℝ, (∀ i, 0 < Q₁ i) ∧ (∀ i, 0 < Q₂ i) ∧
      ∑ i, Q₁ i = 1 ∧ ∑ i, Q₂ i = 1 ∧ ∃ I J : Finset (Fin 2),
        IsReferenceSet Q₁ Q₂ I ∧ IsReferenceSet Q₁ Q₂ J ∧ I.Nonempty ∧ J.Nonempty ∧
        2 * #I ≤ 2 ∧ 2 * #J ≤ 2 ∧ ∃ i, ReferenceNull Q₁ Q₂ I i ∧ ¬ ReferenceNull Q₁ Q₂ J i :=
  (referenceNull_identifiability 2).2 le_rfl

/-! ## Boundary cases -/

-- Without `0 < Q₁ i + Q₂ i` the first clause fails. For these vectors, with component `0`
-- absent from both, `{0, 1}` and `{0, 2}` are reference sets with factors `3 / 2` and `3 / 4`
-- and more than `3 / 2` elements each, and they disagree at component `2`.
private noncomputable def zeroQ₁ : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
private noncomputable def zeroQ₂ : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]

private theorem zero_isReferenceSet :
    IsReferenceSet zeroQ₁ zeroQ₂ {0, 1} ∧ IsReferenceSet zeroQ₁ zeroQ₂ {0, 2} := by
  refine ⟨⟨3 / 2, by norm_num, ?_⟩, ⟨3 / 4, by norm_num, ?_⟩⟩ <;>
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [zeroQ₁, zeroQ₂]

private theorem zero_conflict :
    ReferenceNull zeroQ₁ zeroQ₂ {0, 2} 2 ∧ ¬ ReferenceNull zeroQ₁ zeroQ₂ {0, 1} 2 := by
  norm_num [ReferenceNull, zeroQ₁, zeroQ₂, sum_pair]

-- The conflict forces the positivity assumption to fail, as it does at component `0`.
private theorem zero_not_pos : ¬ ∀ i, 0 < zeroQ₁ i + zeroQ₂ i := fun hpos ↦
  zero_conflict.2 ((((referenceNull_identifiability 3).1 zeroQ₁ zeroQ₂ hpos).2 _ _
    zero_isReferenceSet.1 zero_isReferenceSet.2 (by decide) (by decide) 2).2 zero_conflict.1)

-- With at most one component, a set of at most `d / 2` components is empty, so the second
-- clause needs `2 ≤ d`.
private theorem small_eq_empty {d : ℕ} (hd : d ≤ 1) (I : Finset (Fin d)) (h : 2 * #I ≤ d) :
    I = ∅ :=
  card_eq_zero.1 (by omega)

-- Relative to the empty set both sides of a null hypothesis are `0 / 0 = 0` in Lean.
private theorem referenceNull_empty (Q₁ Q₂ : Fin 2 → ℝ) (i : Fin 2) :
    ReferenceNull Q₁ Q₂ ∅ i := by
  simp [ReferenceNull]
