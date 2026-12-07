/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CodingTreeStructuralEntropy

/-!
# Tests for structural entropy of coding trees

The matrix `X2` on two bins has `x_01 = x_10 = 1` and zero diagonal, so both bins have volume
and cut `1`, the two bins together have volume `2` and cut `0`, and `2m = 2`. The single leaf
coding both bins and the node with two one-bin leaves both have entropy `1`. The tests evaluate
the definitions on these trees, check validity, binarity, heights and the tree classes on
positive and negative examples, and compute minimum entropies with the recurrence theorems.
-/

@[expose] public section

namespace DomainsTest.Biology.Omics.CodingTreeStructuralEntropy

open Finset Domains.Biology.Omics.CodingTreeStructuralEntropy CodingTree

/-- The contact matrix on two bins with one contact of weight `1`. -/
def X2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

theorem X2_nonneg : ∀ i j, 0 ≤ X2 i j := fun i j => by
  simp only [X2]
  split_ifs <;> norm_num

/-! ### Hi-C matrices, bins, volumes and cuts -/

example : IsHiCMatrix X2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [X2, Fin.forall_fin_two]

example : ¬ IsHiCMatrix (fun _ _ => (-1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := fun h => by
  have := h.2.1 0 0
  norm_num at this

example : ¬ IsHiCMatrix
    (fun i j => if (i : ℕ) < j then 1 else 0 : Matrix (Fin 2) (Fin 2) ℝ) := fun h => by
  have := h.1 0 1
  norm_num at this

example : bins 3 1 3 = {1, 2} := by decide

example : bins 3 2 1 = ∅ := by decide

example : (0 : Fin 3) ∉ bins 3 1 3 := by decide

theorem bins_two_zero_two : bins 2 0 2 = univ := by decide

theorem bins_two_zero_one : bins 2 0 1 = {0} := by decide

theorem bins_two_one_two : bins 2 1 2 = {1} := by decide

theorem vol_X2_singleton : ∀ i : Fin 2, vol X2 {i} = 1 := by
  simp [Fin.forall_fin_two, vol, X2, Fin.sum_univ_two]

theorem vol_X2_univ : vol X2 univ = 2 := by
  simp [vol, X2, Fin.sum_univ_two]
  norm_num

theorem cut_X2_singleton : ∀ i : Fin 2, cut X2 {i} = 1 := by
  rw [Fin.forall_fin_two]
  constructor
  · rw [cut, sum_singleton, show ({0}ᶜ : Finset (Fin 2)) = {1} from by decide, sum_singleton]
    simp [X2]
  · rw [cut, sum_singleton, show ({1}ᶜ : Finset (Fin 2)) = {0} from by decide, sum_singleton]
    simp [X2]

example : cut X2 univ = 0 := by simp [cut]

theorem totalWeight_X2 : totalWeight X2 = 2 := by
  simp [totalWeight, X2, Fin.sum_univ_two]
  norm_num

theorem nodeEntropy_X2_singleton_univ (i : Fin 2) : nodeEntropy X2 {i} univ = 1 / 2 := by
  rw [nodeEntropy, cut_X2_singleton, totalWeight_X2, vol_X2_singleton, vol_X2_univ, one_div,
    Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  norm_num

theorem nodeEntropy_X2_singleton_self (i : Fin 2) : nodeEntropy X2 {i} {i} = 0 := by
  simp [nodeEntropy, vol_X2_singleton]

example : nodeEntropy X2 univ univ = 0 := by
  simp [nodeEntropy, vol_X2_univ]

example : nodeEntropy X2 {0} univ ≠ 0 := by
  rw [nodeEntropy_X2_singleton_univ]
  norm_num

/-! ### Shapes of coding trees -/

example : (node [leaf 1, node [leaf 2, leaf 3]]).width = 6 := by decide

example : (node [leaf 1, leaf 2]).width ≠ 2 := by decide

example : widthList [leaf 1, leaf 2] = 3 := by decide

example : widthList [] = 0 := by decide

example : (node [leaf 1, node [leaf 2, leaf 3]]).leaves = 3 := by decide

example : (leaf 5).leaves = 1 := by decide

example : leavesList [leaf 4, node [leaf 1, leaf 1]] = 3 := by decide

example : leavesList [] = 0 := by decide

example : (node [leaf 1, node [leaf 2, leaf 3]]).height = 2 := by decide

example : (leaf 4).height = 0 := by decide

example : heightList [leaf 1, node [leaf 1]] = 1 := by decide

example : heightList [] = 0 := by decide

example : (node [leaf 1, node [leaf 2, leaf 3]]).Valid := by
  simp [Valid, ValidList]

example : ValidList [leaf 1, leaf 2] := by simp [Valid, ValidList]

example : ¬ (leaf 0).Valid := by simp [Valid]

example : ¬ (node []).Valid := by simp [Valid]

example : ¬ ValidList [leaf 1, leaf 0] := by simp [Valid, ValidList]

example : (node [leaf 1, node [leaf 1, leaf 1]]).IsBinary := by
  simp [IsBinary, IsBinaryList]

example : IsBinaryList [leaf 1, node [leaf 2, leaf 3]] := by simp [IsBinary, IsBinaryList]

example : ¬ (node [leaf 1, leaf 1, leaf 1]).IsBinary := by simp [IsBinary]

example : ¬ IsBinaryList [node [leaf 1]] := by simp [IsBinary, IsBinaryList]

example : childBins 3 0 [leaf 1, leaf 2] = [{0}, {1, 2}] := by decide

example : childBins 3 1 [] = [] := by decide

example : childBins 3 0 [leaf 2, leaf 1] ≠ [{0}, {1, 2}] := by decide

/-! ### Entropies of the two trees of `X2` -/

theorem entropy_leaf_two : (leaf 2).entropy X2 0 = 1 := by
  simp only [entropy, Nat.zero_add, bins_two_zero_two, Fin.sum_univ_two,
    nodeEntropy_X2_singleton_univ]
  norm_num

theorem entropyList_two_leaves : entropyList X2 univ 0 [leaf 1, leaf 1] = 1 := by
  simp only [entropyList, entropy, width, Nat.zero_add, bins_two_zero_one, sum_singleton,
    nodeEntropy_X2_singleton_univ, nodeEntropy_X2_singleton_self]
  rw [show (1 + 1 : ℕ) = 2 from rfl, bins_two_one_two, sum_singleton,
    nodeEntropy_X2_singleton_univ, nodeEntropy_X2_singleton_self]
  norm_num

example : entropyList X2 univ 0 [] = 0 := by simp [entropyList]

theorem entropy_two_leaves : (node [leaf 1, leaf 1]).entropy X2 0 = 1 := by
  simp only [entropy, widthList, width, Nat.zero_add, Nat.add_zero]
  rw [show (1 + 1 : ℕ) = 2 from rfl, bins_two_zero_two]
  exact entropyList_two_leaves

example : (leaf 2).entropy X2 0 ≠ 0 := by
  rw [entropy_leaf_two]
  norm_num

/-! ### Classes of coding trees -/

example : node [leaf 1, leaf 1] ∈ codingTrees 2 2 := ⟨by simp [Valid, ValidList], rfl, rfl⟩

example : leaf 2 ∉ codingTrees 2 2 := fun h => by
  have := h.2.2
  simp [leaves] at this

example : node [leaf 1, leaf 1] ∈ binaryTrees 2 2 :=
  ⟨⟨by simp [Valid, ValidList], rfl, rfl⟩, by simp [IsBinary, IsBinaryList]⟩

example : node [leaf 1, leaf 1, leaf 1] ∉ binaryTrees 3 3 := fun h => by
  have := h.2
  simp [IsBinary] at this

theorem leaf_mem_heightTrees : leaf 2 ∈ heightTrees 2 1 0 :=
  ⟨⟨by simp [Valid], rfl, rfl⟩, by simp [height]⟩

example : node [leaf 1, leaf 1] ∉ heightTrees 2 2 0 := fun h => by
  have := h.2
  simp [height] at this

example : node [leaf 1, leaf 1] ∈ heightTreesAtMost 2 3 1 :=
  ⟨by simp [Valid, ValidList], rfl, by decide, by decide⟩

example : node [leaf 1, leaf 1] ∉ heightTreesAtMost 2 1 1 := fun h => by
  have := h.2.2.1
  simp [leaves, leavesList] at this

example : ([] : List CodingTree) ∈ heightForests 0 0 0 :=
  ⟨by simp [ValidList], rfl, rfl, by simp⟩

example : [leaf 1, node [leaf 1]] ∉ heightForests 2 2 0 := fun h => by
  have := h.2.2.2 (node [leaf 1]) (by simp)
  simp [height] at this

theorem heightTrees_two_two_zero : heightTrees 2 2 0 = ∅ := by
  ext T
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, -, hl⟩, hh⟩
  cases T with
  | leaf w => simp [leaves] at hl
  | node cs => simp [height] at hh

theorem heightForests_two_two_zero : heightForests 2 2 0 = {[leaf 1, leaf 1]} := by
  ext cs
  constructor
  · rintro ⟨hv, hw, hl, hh⟩
    have hleaf : ∀ c ∈ cs, ∃ w, c = leaf w := by
      intro c hc
      cases c with
      | leaf w => exact ⟨w, rfl⟩
      | node ds =>
        have := hh _ hc
        simp [height] at this
    match cs, hv, hw, hl, hleaf with
    | [], _, _, hl, _ => simp [leavesList] at hl
    | [c], _, _, hl, hleaf =>
      obtain ⟨w, rfl⟩ := hleaf c (by simp)
      simp [leavesList, leaves] at hl
    | [c₁, c₂], hv, hw, _, hleaf =>
      obtain ⟨w₁, rfl⟩ := hleaf c₁ (by simp)
      obtain ⟨w₂, rfl⟩ := hleaf c₂ (by simp)
      simp only [ValidList, Valid, and_true] at hv
      obtain ⟨h₁, h₂⟩ := hv
      simp only [widthList, width, Nat.add_zero] at hw
      obtain rfl : w₁ = 1 := by omega
      obtain rfl : w₂ = 1 := by omega
      exact Set.mem_singleton _
    | c₁ :: c₂ :: c₃ :: rest, _, _, hl, hleaf =>
      obtain ⟨w₁, rfl⟩ := hleaf c₁ (by simp)
      obtain ⟨w₂, rfl⟩ := hleaf c₂ (by simp)
      obtain ⟨w₃, rfl⟩ := hleaf c₃ (by simp)
      simp only [leavesList, leaves] at hl
      omega
  · rintro rfl
    exact ⟨by simp [ValidList, Valid], rfl, rfl, by simp [height]⟩

/-! ### Minimum entropies and optimal trees -/

theorem minForestEntropy_two_two_zero :
    minForestEntropy X2 univ 0 (heightForests 2 2 0) = 1 := by
  rw [heightForests_two_two_zero, minForestEntropy, Set.image_singleton, csInf_singleton,
    entropyList_two_leaves]

example : minForestEntropy X2 univ 0 (∅ : Set (List CodingTree)) = 0 := by
  simp [minForestEntropy]

example : minEntropy X2 0 (heightTrees 2 1 3) = 1 := by
  have := minEntropy_heightTrees_one (X := X2) (a := 0) (b := 2) (h := 3) (by norm_num)
  simpa [entropy_leaf_two] using this

example : minEntropy X2 0 (heightTrees 2 2 1) = 1 := by
  have := minEntropy_heightTrees_succ (X := X2) (a := 0) (b := 2) (k := 2) (h := 0) le_rfl
  rw [Nat.sub_zero, bins_two_zero_two, minForestEntropy_two_two_zero] at this
  exact this

example : minEntropy X2 0 (heightTrees 2 2 0) = 0 := by
  simp [minEntropy, heightTrees_two_two_zero]

theorem isOptimal_leaf_two : IsOptimal X2 0 (heightTrees 2 1 0) (leaf 2) := by
  refine ⟨leaf_mem_heightTrees, fun T hT => ?_⟩
  obtain ⟨⟨-, hw, -⟩, hh⟩ := hT
  cases T with
  | leaf w =>
    simp only [width] at hw
    rw [hw]
  | node cs => simp [height] at hh

example : ¬ IsOptimal X2 0 (binaryTrees 2 2) (leaf 2) := fun h => by
  have := h.1.1.2.2
  simp [leaves] at this

/-! ### The recurrence on `X2` -/

example : minEntropy X2 0 (binaryTrees 2 2) ≤
    minEntropy X2 0 (binaryTrees 1 1) + minEntropy X2 1 (binaryTrees 1 1) +
      nodeEntropy X2 (bins 2 0 1) (bins 2 0 2) + nodeEntropy X2 (bins 2 1 2) (bins 2 0 2) := by
  have h := (isLeast_minEntropy_binaryTrees (X := X2) (a := 0) (b := 2) (k := 2)
    X2_nonneg le_rfl le_rfl).2
  exact h ⟨1, 1, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl, le_rfl, rfl⟩

example : ∃ T : CodingTree, T.Valid ∧ T.width = 2 ∧ T.leaves = 2 ∧ T.entropy X2 0 ≤ 1 := by
  obtain ⟨T, hv, hw, hl, he⟩ :=
    exists_refinement (X := X2) X2_nonneg (leaf 2) (by simp [Valid]) (by decide)
  exact ⟨T, hv, hw, hl, (he 0).trans_eq entropy_leaf_two⟩

end DomainsTest.Biology.Omics.CodingTreeStructuralEntropy
