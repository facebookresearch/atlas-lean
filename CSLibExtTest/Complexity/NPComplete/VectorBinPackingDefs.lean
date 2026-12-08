/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VectorBinPackingDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : VectorBinPackingInstance) :
    vectorBinPackingDec (bitEncode i) = true ↔ WellFormed i ∧ VectorBinPackingFeasible i := by
  simp [vectorBinPackingDec, bitDecode_bitEncode]

/-- A coordinate `(p, q)` reads as `p / q`; with `q = 0` it reads as `0`, Lean's `x / 0`. -/
example : coord ((2, [[(1, 2), (3, 0)]], 1) : VectorBinPackingInstance) ⟨0, by decide⟩
      ⟨0, by decide⟩ = 1 / 2 ∧
    coord ((2, [[(1, 2), (3, 0)]], 1) : VectorBinPackingInstance) ⟨0, by decide⟩
      ⟨1, by decide⟩ = 0 := by
  simp [coord]

/-- Two items `v` and `w` in dimension `2`, and `K` bins. -/
private abbrev two (v w : List (ℕ × ℕ)) (K : ℕ) : VectorBinPackingInstance := (2, [v, w], K)

/-- With one bin, the load of coordinate `c` is the sum of both items' coordinates. -/
private theorem one_bin_load (v w : List (ℕ × ℕ)) (σ : Item (two v w 1) → Fin 1)
    (b : Fin 1) (c : Fin 2) :
    ∑ j ∈ Finset.univ.filter (fun j => σ j = b), coord (two v w 1) j c =
      coord (two v w 1) ⟨0, by simp⟩ c + coord (two v w 1) ⟨1, by simp⟩ c := by
  rw [Finset.filter_true_of_mem (fun j _ => Subsingleton.elim _ _)]
  exact Fin.sum_univ_two _

/-- Two items of `(1/2, 1/2)` fit together in one bin: accepted with `K = 1`. -/
example : vectorBinPackingDec (bitEncode (two [(1, 2), (1, 2)] [(1, 2), (1, 2)] 1)) = true := by
  have hw : WellFormed (two [(1, 2), (1, 2)] [(1, 2), (1, 2)] 1) := by unfold WellFormed; decide
  have hf : VectorBinPackingFeasible (two [(1, 2), (1, 2)] [(1, 2), (1, 2)] 1) := by
    refine ⟨fun _ => 0, fun b c => ?_⟩
    rw [one_bin_load]
    fin_cases c <;> norm_num [coord]
  simp [vectorBinPackingDec, bitDecode_bitEncode, hw, hf]

/-- Two items of `(2/3, 0)` load the first coordinate of the one bin with `4/3 > 1`. -/
private theorem heavy_infeasible :
    ¬ VectorBinPackingFeasible (two [(2, 3), (0, 1)] [(2, 3), (0, 1)] 1) := by
  rintro ⟨σ, h⟩
  have := h 0 0
  rw [one_bin_load] at this
  norm_num [coord] at this

/-- The decision problem rejects the well-formed instance of two `(2/3, 0)` items in one bin. -/
example : WellFormed (two [(2, 3), (0, 1)] [(2, 3), (0, 1)] 1) ∧
    vectorBinPackingDec (bitEncode (two [(2, 3), (0, 1)] [(2, 3), (0, 1)] 1)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [vectorBinPackingDec, bitDecode_bitEncode, heavy_infeasible]⟩

/-- A zero denominator is malformed, although the coordinate then reads as `0` and fits. -/
example : ¬ WellFormed (two [(3, 0), (0, 1)] [(0, 1), (0, 1)] 1) := by
  unfold WellFormed; decide

/-- A coordinate above `1` is malformed. -/
example : ¬ WellFormed (two [(3, 2), (0, 1)] [(0, 1), (0, 1)] 1) := by
  unfold WellFormed; decide

/-- The dimension must be at least `2`. -/
example : ¬ WellFormed ((1, [[(1, 2)]], 1) : VectorBinPackingInstance) := by
  unfold WellFormed; decide

/-- An item with the wrong number of coordinates is malformed. -/
example : ¬ WellFormed (two [(1, 2)] [(1, 2), (1, 2)] 1) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : vectorBinPackingDec [true] = false := by
  have h : bitDecode (α := VectorBinPackingInstance) [true] = none := rfl
  simp [vectorBinPackingDec, h]

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
