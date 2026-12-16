/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimalLeftDeepJoinTreeCrossProductsInstance) :
    optimalLeftDeepJoinTreeCrossProductsDec (bitEncode i) = true ↔ WellFormed i ∧ OptimalLeftDeepJoinTreeCrossProductsFeasible i := by
  simp [optimalLeftDeepJoinTreeCrossProductsDec, bitDecode_bitEncode]

/-- Two relations of sizes `2` and `3` with join selectivity `1 / 2`. -/
private abbrev pair : OptimalLeftDeepJoinTreeCrossProductsInstance := ([2, 3], [(0, 1, 1, 2)], 3)

/-- `selectivity` reads the listed entry in either order of the two relations. -/
example : selectivity pair 0 1 = 1 / 2 ∧ selectivity pair 1 0 = 1 / 2 := by
  norm_num [selectivity]

/-- A pair with no listed entry, and the diagonal, have selectivity `1` (a cross product). -/
example : selectivity (([2, 3, 5], [(0, 1, 1, 2)], 0) : OptimalLeftDeepJoinTreeCrossProductsInstance)
      0 2 = 1 ∧
    selectivity pair 1 1 = 1 := by
  norm_num [selectivity]

/-- Two relations of sizes `2` and `3` with no join predicate. -/
private abbrev cross (K : ℕ) : OptimalLeftDeepJoinTreeCrossProductsInstance := ([2, 3], [], K)

/-- Every order of the two relations outputs the full cross product, `2 · 3 = 6` tuples. -/
private theorem cOut_cross (K : ℕ) (π : Equiv.Perm (Relation (cross K))) :
    cOut (cross K) π = 6 := by
  have h1 : (Finset.univ.filter fun k : Relation (cross K) => 0 < (k : ℕ)) = {1} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    simp at hk ⊢
    omega
  have h2 : (Finset.univ.filter (· ≤ (1 : Relation (cross K)))) = Finset.univ := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    simp at hk ⊢
    omega
  simp only [cOut, prefixCardinality, h1, Finset.sum_singleton, h2]
  rw [Equiv.prod_comp π (fun a => (cardinality (cross K) a : ℚ))]
  simp [selectivity, cardinality]
  norm_num

/-- Joining in the order of the identity costs `6`, meeting the bound `6`. -/
example : optimalLeftDeepJoinTreeCrossProductsDec (bitEncode (cross 6)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 1, by rw [cOut_cross]; norm_num⟩

/-- Every order costs `6`, above the bound `5`. -/
example :
    WellFormed (cross 5) ∧ optimalLeftDeepJoinTreeCrossProductsDec (bitEncode (cross 5)) = false := by
  have hf : ¬ OptimalLeftDeepJoinTreeCrossProductsFeasible (cross 5) := by
    rintro ⟨π, h⟩
    rw [cOut_cross] at h
    norm_num at h
  exact ⟨by unfold WellFormed; decide,
    by simp [optimalLeftDeepJoinTreeCrossProductsDec, bitDecode_bitEncode, hf]⟩

/-- A selectivity above `1` is malformed. -/
example :
    optimalLeftDeepJoinTreeCrossProductsDec (bitEncode
      (([2, 3], [(0, 1, 3, 2)], 10) : OptimalLeftDeepJoinTreeCrossProductsInstance)) = false := by
  have hw : ¬ WellFormed (([2, 3], [(0, 1, 3, 2)], 10) :
      OptimalLeftDeepJoinTreeCrossProductsInstance) := by
    unfold WellFormed; decide
  simp [optimalLeftDeepJoinTreeCrossProductsDec, bitDecode_bitEncode, hw]

/-- An empty relation, an entry listed with `i > j`, and no relations at all are malformed. -/
example : ¬ WellFormed (([0, 3], [], 1) : OptimalLeftDeepJoinTreeCrossProductsInstance) ∧
    ¬ WellFormed (([2, 3], [(1, 0, 1, 2)], 1) : OptimalLeftDeepJoinTreeCrossProductsInstance) ∧
      ¬ WellFormed (([], [], 1) : OptimalLeftDeepJoinTreeCrossProductsInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimalLeftDeepJoinTreeCrossProductsDec [true] = false := by
  have h : bitDecode (α := OptimalLeftDeepJoinTreeCrossProductsInstance) [true] = none := rfl
  simp [optimalLeftDeepJoinTreeCrossProductsDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
