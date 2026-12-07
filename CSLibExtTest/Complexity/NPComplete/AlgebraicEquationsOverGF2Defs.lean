/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : AlgebraicEquationsOverGF2Instance) :
    algebraicEquationsOverGF2Dec (bitEncode i) = true ↔
      WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  simp [algebraicEquationsOverGF2Dec, bitDecode_bitEncode]

private theorem rejects_malformed (i : AlgebraicEquationsOverGF2Instance)
    (h : ¬ WellFormed i) : algebraicEquationsOverGF2Dec (bitEncode i) = false := by
  simp [algebraicEquationsOverGF2Dec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : algebraicEquationsOverGF2Dec [true] = false := by
  have h : bitDecode (α := AlgebraicEquationsOverGF2Instance) [true] = none := rfl
  simp [algebraicEquationsOverGF2Dec, h]

/-- The single equation `x₀ = 0` over one variable is solved by `x₀ = 0`. -/
example : algebraicEquationsOverGF2Dec (bitEncode (1, [[[0]]])) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, ?_⟩
  simp [poly, term, var]

/-- The empty term is the constant `1`, so the equation `1 = 0` has no solution. -/
example : ¬ AlgebraicEquationsOverGF2Feasible (0, [[[]]]) := by
  rintro ⟨u, h⟩
  have h1 : (1 : ZMod 2) = 0 := by simpa [poly, term] using h [[]] (by simp)
  exact absurd h1 (by decide)

/-- A repeated term contributes `t + t = 0`: the polynomial `1 + 1` vanishes. -/
example : AlgebraicEquationsOverGF2Feasible (0, [[[], []]]) :=
  ⟨fun _ => 0, by
    intro P hP
    simp only [List.mem_singleton] at hP
    subst hP
    simp [poly, term]
    decide⟩

/-- A term with a repeated variable is malformed. -/
example : ¬ WellFormed (1, [[[0, 0]]]) := by unfold WellFormed; decide

/-- A variable index `j ≥ n` is malformed, so the instance is rejected. -/
example : algebraicEquationsOverGF2Dec (bitEncode (1, [[[1]]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
