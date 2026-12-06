/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CuttingStockDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CuttingStockInstance) :
    cuttingStockDec (bitEncode i) = true ↔ WellFormed i ∧ CuttingStockFeasible i := by
  simp [cuttingStockDec, bitDecode_bitEncode]

/-- A size is the fraction `(numerator, denominator)`, and a zero denominator reads as `0`. -/
example : size ([((1, 2), 2)], 1) ⟨0, by decide⟩ = 1 / 2 ∧
    size ([((1, 0), 1)], 1) ⟨0, by decide⟩ = 0 := by
  constructor <;> norm_num [size]

/-- Two halves fill one bin exactly. -/
private theorem halves_feasible : CuttingStockFeasible ([((1, 2), 2)], 1) := by
  refine ⟨fun _ _ => 2, fun b => ?_, fun j => ?_⟩
  · change ∑ j : Fin 1, ((2 : ℕ) : ℚ) * size ([((1, 2), 2)], 1) j ≤ 1
    norm_num [size]
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by simp at hj; omega
    rfl

/-- The decision problem accepts two halves in one bin. -/
example : cuttingStockDec (bitEncode (([((1, 2), 2)], 1) : CuttingStockInstance)) = true := by
  have hw : WellFormed (([((1, 2), 2)], 1) : CuttingStockInstance) := by
    unfold WellFormed; decide
  simp [cuttingStockDec, bitDecode_bitEncode, hw, halves_feasible]

/-- Two pieces of size `2 / 3` overflow a single bin. -/
private theorem thirds_infeasible : ¬ CuttingStockFeasible ([((2, 3), 2)], 1) := by
  rintro ⟨c, hbin, hdem⟩
  have hb : ∑ j : Fin 1, (c 0 j : ℚ) * size ([((2, 3), 2)], 1) j ≤ 1 := hbin 0
  have hd : ∑ b : Fin 1, c b 0 = 2 := hdem 0
  simp only [Fin.sum_univ_one] at hb hd
  rw [hd] at hb
  norm_num [size] at hb

/-- The decision problem rejects the well-formed thirds. -/
example : WellFormed (([((2, 3), 2)], 1) : CuttingStockInstance) ∧
    cuttingStockDec (bitEncode (([((2, 3), 2)], 1) : CuttingStockInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [cuttingStockDec, bitDecode_bitEncode, thirds_infeasible]

/-- The bin count is not constrained: no pieces and no bins are well formed and accepted. -/
example : cuttingStockDec (bitEncode (([], 0) : CuttingStockInstance)) = true := by
  have hw : WellFormed (([], 0) : CuttingStockInstance) := by unfold WellFormed; decide
  have hf : CuttingStockFeasible (([], 0) : CuttingStockInstance) :=
    ⟨fun b => b.elim0, fun b => b.elim0, fun j => absurd j.2 (by simp)⟩
  simp [cuttingStockDec, bitDecode_bitEncode, hw, hf]

/-- A zero denominator makes the size `0`, so the piece fits. -/
private theorem zero_den_feasible : CuttingStockFeasible ([((1, 0), 1)], 1) := by
  refine ⟨fun _ _ => 1, fun b => ?_, fun j => ?_⟩
  · change ∑ j : Fin 1, ((1 : ℕ) : ℚ) * size ([((1, 0), 1)], 1) j ≤ 1
    norm_num [size]
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by simp at hj; omega
    rfl

/-- Well-formedness requires a positive denominator, so the decision problem rejects it. -/
example : ¬ WellFormed (([((1, 0), 1)], 1) : CuttingStockInstance) ∧
    cuttingStockDec (bitEncode (([((1, 0), 1)], 1) : CuttingStockInstance)) = false := by
  have hw : ¬ WellFormed (([((1, 0), 1)], 1) : CuttingStockInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [cuttingStockDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a piece longer than a bin. -/
example : ¬ WellFormed (([((3, 2), 1)], 2) : CuttingStockInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : cuttingStockDec [true] = false := by
  have h : bitDecode (α := CuttingStockInstance) [true] = none := rfl
  simp [cuttingStockDec, h]

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
