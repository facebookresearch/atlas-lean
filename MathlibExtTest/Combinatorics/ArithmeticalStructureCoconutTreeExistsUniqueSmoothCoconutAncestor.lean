/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTreeExistsUniqueSmoothCoconutAncestor

/-!
# Tests for the unique smooth ancestor on coconut trees

On `CT(2, 2)`, the non-smooth structure with `d = (1, 2)` and `r = (2, 2)` on
the path and `d = (2, 2)`, `r = (1, 1)` on the leaves has the smooth structure
on `CT(1, 2)` as its unique smooth ancestor, while the smooth structure with
`d = (3, 1)`, `r = (1, 3)` on the path is its own unique smooth ancestor.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.ArithmeticalStructureCoconutTreeExistsUniqueSmoothCoconutAncestor

private def nonsmoothLabels : (Fin 2 ⊕ Fin 2 → ℕ) × (Fin 2 ⊕ Fin 2 → ℕ) :=
  (Sum.elim ![1, 2] ![2, 2], Sum.elim ![2, 2] ![1, 1])

private def smoothLabels : (Fin 2 ⊕ Fin 2 → ℕ) × (Fin 2 ⊕ Fin 2 → ℕ) :=
  (Sum.elim ![3, 1] ![3, 3], Sum.elim ![1, 3] ![1, 1])

private def ancestorLabels : (Fin 1 ⊕ Fin 2 → ℕ) × (Fin 1 ⊕ Fin 2 → ℕ) :=
  (Sum.elim ![1] ![2, 2], Sum.elim ![2] ![1, 1])

private theorem nbr_first : {w | (coconutTree 2 2).Adj (.inl 0) w} = {Sum.inl 1} := by
  ext (k | k)
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, coconutTree_adj_inl_inl,
      Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    have hk := k.isLt
    omega
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, coconutTree_adj_inl_inr,
      Fin.val_zero]
    fin_cases k <;> decide

private theorem nbr_central : {w | (coconutTree 2 2).Adj (.inl 1) w} =
    {Sum.inl 0, Sum.inr 0, Sum.inr 1} := by
  ext (k | k)
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      coconutTree_adj_inl_inl, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Sum.inl_ne_inr, or_false]
    have hk := k.isLt
    omega
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      coconutTree_adj_inl_inr, Fin.val_one]
    fin_cases k <;> decide

private theorem nbr_leaf (l : Fin 2) :
    {w | (coconutTree 2 2).Adj (.inr l) w} = {Sum.inl 1} := by
  ext (k | k)
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff,
      Fin.val_one]
    rw [SimpleGraph.adj_comm, coconutTree_adj_inl_inr]
    have hk := k.isLt
    omega
  · have hneg : ¬(coconutTree 2 2).Adj (.inr l) (.inr k) :=
      coconutTree_not_adj_inr_inr _ _
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [iff_false_intro hneg]
    simp

private theorem nonsmooth_structure :
    IsArithmeticalStructure (coconutTree 2 2) nonsmoothLabels.1 nonsmoothLabels.2 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro (j | l)
    · fin_cases j
      · simp only [Fin.mk_zero]
        rw [nbr_first, finsum_mem_singleton]
        rfl
      · simp only [Fin.mk_one]
        rw [nbr_central, finsum_mem_insert _ (by simp) (Set.toFinite _),
          finsum_mem_insert _ (by simp) (Set.toFinite _), finsum_mem_singleton]
        rfl
    · rw [nbr_leaf l, finsum_mem_singleton]
      fin_cases l <;> rfl
  · intro g hg
    have h1 : nonsmoothLabels.2 (.inr 0) = 1 := rfl
    have hdiv := hg (.inr 0)
    rw [h1] at hdiv
    exact Nat.dvd_one.mp hdiv

private theorem smooth_structure :
    IsArithmeticalStructure (coconutTree 2 2) smoothLabels.1 smoothLabels.2 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro (j | l)
    · fin_cases j
      · simp only [Fin.mk_zero]
        rw [nbr_first, finsum_mem_singleton]
        rfl
      · simp only [Fin.mk_one]
        rw [nbr_central, finsum_mem_insert _ (by simp) (Set.toFinite _),
          finsum_mem_insert _ (by simp) (Set.toFinite _), finsum_mem_singleton]
        rfl
    · rw [nbr_leaf l, finsum_mem_singleton]
      fin_cases l <;> rfl
  · intro g hg
    have h1 : smoothLabels.2 (.inl 0) = 1 := rfl
    have hdiv := hg (.inl 0)
    rw [h1] at hdiv
    exact Nat.dvd_one.mp hdiv

private theorem smooth_is_smooth : IsSmoothCoconut 2 2 smoothLabels.1 smoothLabels.2 :=
  ⟨smooth_structure, by decide, by decide⟩

private theorem smooth_labels : coconutSmoothPath 0 nonsmoothLabels = ancestorLabels := by
  decide

private theorem ancestor_structure :
    IsArithmeticalStructure (coconutTree 1 2) ancestorLabels.1 ancestorLabels.2 := by
  have h := nonsmooth_structure.coconutSmoothPath (by decide) 0 (by decide) (by decide)
  simpa only [smooth_labels] using h

private theorem ancestor_is_smooth : IsSmoothCoconut 1 2 ancestorLabels.1 ancestorLabels.2 :=
  ⟨ancestor_structure, by decide, by decide⟩

-- The non-smooth structure on `CT(2, 2)` has path length one.
example (y : Σ q : ℕ, (Fin q ⊕ Fin 2 → ℕ) × (Fin q ⊕ Fin 2 → ℕ))
    (hy : 1 ≤ y.1 ∧ y.1 ≤ 2 ∧ IsSmoothCoconut y.1 2 y.2.1 y.2.2 ∧
      CoconutAncestor 2 2 nonsmoothLabels y.1 2 y.2) : y.1 = 1 := by
  obtain ⟨w, hw, huniq⟩ := IsArithmeticalStructure.existsUnique_smooth_coconutAncestor
    (s := 2) (by decide) nonsmooth_structure (by decide)
  let c : Σ q : ℕ, (Fin q ⊕ Fin 2 → ℕ) × (Fin q ⊕ Fin 2 → ℕ) := ⟨1, ancestorLabels⟩
  have hc : 1 ≤ c.1 ∧ c.1 ≤ 2 ∧ IsSmoothCoconut c.1 2 c.2.1 c.2.2 ∧
      CoconutAncestor 2 2 nonsmoothLabels c.1 2 c.2 := by
    refine ⟨by decide, by decide, ancestor_is_smooth, ?_⟩
    have hrefl : CoconutAncestor 1 2 (coconutSmoothPath 0 nonsmoothLabels) 1 2 ancestorLabels := by
      rw [smooth_labels]
      exact CoconutAncestor.refl ancestorLabels
    exact CoconutAncestor.smoothPath nonsmoothLabels ancestorLabels 0 (by decide) (by decide)
      hrefl
  have heq1 : c.1 = w.1 := congrArg Sigma.fst (huniq c hc)
  have heq2 : y.1 = w.1 := congrArg Sigma.fst (huniq y hy)
  have hc1 : c.1 = 1 := rfl
  omega

-- The smooth structure on `CT(2, 2)` is its own ancestor, so the path length is two.
example (y : Σ q : ℕ, (Fin q ⊕ Fin 2 → ℕ) × (Fin q ⊕ Fin 2 → ℕ))
    (hy : 1 ≤ y.1 ∧ y.1 ≤ 2 ∧ IsSmoothCoconut y.1 2 y.2.1 y.2.2 ∧
      CoconutAncestor 2 2 smoothLabels y.1 2 y.2) : y.1 = 2 := by
  obtain ⟨w, hw, huniq⟩ := IsArithmeticalStructure.existsUnique_smooth_coconutAncestor
    (s := 2) (by decide) smooth_structure (by decide)
  let c : Σ q : ℕ, (Fin q ⊕ Fin 2 → ℕ) × (Fin q ⊕ Fin 2 → ℕ) := ⟨2, smoothLabels⟩
  have hc : 1 ≤ c.1 ∧ c.1 ≤ 2 ∧ IsSmoothCoconut c.1 2 c.2.1 c.2.2 ∧
      CoconutAncestor 2 2 smoothLabels c.1 2 c.2 :=
    ⟨by decide, by decide, smooth_is_smooth, CoconutAncestor.refl smoothLabels⟩
  have heq1 : c.1 = w.1 := congrArg Sigma.fst (huniq c hc)
  have heq2 : y.1 = w.1 := congrArg Sigma.fst (huniq y hy)
  have hc1 : c.1 = 2 := rfl
  omega

end MathlibExtTest.Combinatorics.ArithmeticalStructureCoconutTreeExistsUniqueSmoothCoconutAncestor
