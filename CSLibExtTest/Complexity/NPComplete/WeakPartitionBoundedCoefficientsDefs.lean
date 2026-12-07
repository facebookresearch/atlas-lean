/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.Complexity.NPComplete.WeakPartition (WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (K : ℕ) (i : PartitionInstance) :
    weakPartitionBoundedCoefficientsDec K (bitEncode i) = true ↔
      WellFormed i ∧ WeakPartitionBoundedCoefficientsFeasible K i := by
  simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode]

/-- `1 · 1 + 1 · 2 - 1 · 3 = 0` with coefficients bounded by `1`: accepted for `K = 1`. -/
example : weakPartitionBoundedCoefficientsDec 1 (bitEncode ([1, 2, 3] : PartitionInstance)) =
    true := by
  have hw : WellFormed ([1, 2, 3] : PartitionInstance) := by
    unfold WeakPartition.WellFormed; decide
  have hf : WeakPartitionBoundedCoefficientsFeasible 1 [1, 2, 3] := by
    refine ⟨![1, 1, -1], fun h => absurd (congrFun h 0) (by simp), fun j => ?_, ?_⟩
    · change |(![1, 1, -1] : Fin 3 → ℤ) j| ≤ 1
      fin_cases j <;> simp
    · change ∑ j : Fin 3, (![1, 1, -1] : Fin 3 → ℤ) j * (([1, 2, 3] : List ℕ).get j : ℤ) = 0
      simp [Fin.sum_univ_three]
  simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode, hw, hf]

/-- With coefficients in `{-1, 0, 1}`, `x₀ + 2x₁ + 4x₂ = 0` forces `x = 0`. -/
private theorem powers_infeasible : ¬ WeakPartitionBoundedCoefficientsFeasible 1 [1, 2, 4] := by
  rintro ⟨x, hx, hb, hs⟩
  change ∑ j : Fin 3, x j * (([1, 2, 4] : List ℕ).get j : ℤ) = 0 at hs
  simp [Fin.sum_univ_three] at hs
  have h0 := abs_le.1 (hb 0)
  have h1 := abs_le.1 (hb 1)
  have h2 := abs_le.1 (hb 2)
  push_cast at h0 h1 h2
  apply hx
  funext j
  change x j = 0
  fin_cases j <;> simp <;> omega

/-- The decision problem rejects the well-formed instance `[1, 2, 4]` for `K = 1`. -/
example : WellFormed ([1, 2, 4] : PartitionInstance) ∧
    weakPartitionBoundedCoefficientsDec 1 (bitEncode ([1, 2, 4] : PartitionInstance)) = false :=
  ⟨by unfold WeakPartition.WellFormed; decide,
    by simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode, powers_infeasible]⟩

/-- The bound matters: with `K = 2`, `2 · 1 - 1 · 2 = 0` balances `[1, 2, 4]`. -/
example : WeakPartitionBoundedCoefficientsFeasible 2 [1, 2, 4] := by
  refine ⟨![2, -1, 0], fun h => absurd (congrFun h 0) (by simp), fun j => ?_, ?_⟩
  · change |(![2, -1, 0] : Fin 3 → ℤ) j| ≤ 2
    fin_cases j <;> simp
  · change ∑ j : Fin 3, (![2, -1, 0] : Fin 3 → ℤ) j * (([1, 2, 4] : List ℕ).get j : ℤ) = 0
    simp [Fin.sum_univ_three]

/-- A zero size is malformed, although the vector `(1, 0)` then balances `[0, 1]`. -/
example : WeakPartitionBoundedCoefficientsFeasible 1 [0, 1] ∧
    ¬ WellFormed ([0, 1] : PartitionInstance) := by
  refine ⟨⟨![1, 0], fun h => absurd (congrFun h 0) (by simp), fun j => ?_, ?_⟩,
    by unfold WeakPartition.WellFormed; decide⟩
  · change |(![1, 0] : Fin 2 → ℤ) j| ≤ 1
    fin_cases j <;> simp
  · change ∑ j : Fin 2, (![1, 0] : Fin 2 → ℤ) j * (([0, 1] : List ℕ).get j : ℤ) = 0
    simp [Fin.sum_univ_two]

/-- A lone continuation bit is a truncated instance encoding. -/
example (K : ℕ) : weakPartitionBoundedCoefficientsDec K [true] = false := by
  have h : bitDecode (α := PartitionInstance) [true] = none := rfl
  simp [weakPartitionBoundedCoefficientsDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
