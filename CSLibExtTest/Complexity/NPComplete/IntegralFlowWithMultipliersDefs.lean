/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Source `0`, middle vertex `1` with multiplier `h`, sink `2`; arcs `0 → 1` of capacity `1` and
`1 → 2` of capacity `2`; requirement `2`. -/
private abbrev chain (h : ℕ) : IntegralFlowWithMultipliersInstance :=
  (3, 0, 2, [(0, 1, 1), (1, 2, 2)], [0, h, 0], 2)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegralFlowWithMultipliersInstance) :
    integralFlowWithMultipliersDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegralFlowWithMultipliersFeasible i := by
  simp [integralFlowWithMultipliersDec, bitDecode_bitEncode]

/-- `inflow` and `outflow` add the flows on the arcs entering and leaving a vertex. -/
example (f : ℕ → ℕ) : inflow (chain 2) f 1 = f 0 ∧ outflow (chain 2) f 1 = f 1 ∧
    inflow (chain 2) f 2 = f 1 ∧ outflow (chain 2) f 2 = 0 := by
  simp [inflow, outflow, Finset.sum_filter, Finset.sum_range_succ]

/-- With multiplier `2`, one unit into the middle vertex becomes two units into the sink. -/
private theorem chain2_feasible : IntegralFlowWithMultipliersFeasible (chain 2) :=
  ⟨fun k => if k = 0 then 1 else 2, by decide, by decide, by decide⟩

/-- The decision problem accepts the chain with multiplier `2`. -/
example : integralFlowWithMultipliersDec (bitEncode (chain 2)) = true := by
  have hw : WellFormed (chain 2) := by unfold WellFormed; decide
  simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, hw, chain2_feasible]

/-- With multiplier `1`, the capacity `1` into the middle vertex caps the sink's inflow at `1`. -/
private theorem chain1_infeasible : ¬ IntegralFlowWithMultipliersFeasible (chain 1) := by
  rintro ⟨f, hcap, hcons, hR⟩
  have h0 := hcap 0 (by decide)
  have h1 := hcons 1 (by decide) (by decide) (by decide)
  simp [inflow, outflow, Finset.sum_filter, Finset.sum_range_succ] at h0 h1 hR
  omega

/-- The decision problem rejects the well-formed chain with multiplier `1`. -/
example : WellFormed (chain 1) ∧
    integralFlowWithMultipliersDec (bitEncode (chain 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, chain1_infeasible]

/-- One arc `0 → 1` from the source to the sink with no multiplier list at all. -/
private abbrev noMultipliers : IntegralFlowWithMultipliersInstance := (2, 0, 1, [(0, 1, 1)], [], 1)

/-- With no middle vertex, feasibility alone ignores the multiplier list. -/
private theorem noMultipliers_feasible : IntegralFlowWithMultipliersFeasible noMultipliers :=
  ⟨fun _ => 1, by decide, by decide, by decide⟩

/-- Well-formedness requires one multiplier per vertex, so the decision problem rejects it. -/
example : ¬ WellFormed noMultipliers ∧
    integralFlowWithMultipliersDec (bitEncode noMultipliers) = false := by
  have hw : ¬ WellFormed noMultipliers := by unfold WellFormed; decide
  exact ⟨hw, by simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a middle vertex with multiplier `0`. -/
example : ¬ WellFormed (chain 0) := by unfold WellFormed; decide

/-- Malformed: source equal to sink, and an arc of capacity `0`. -/
example : ¬ WellFormed ((2, 0, 0, [(0, 1, 1)], [0, 0], 1) : IntegralFlowWithMultipliersInstance) ∧
    ¬ WellFormed ((2, 0, 1, [(0, 1, 0)], [0, 0], 1) : IntegralFlowWithMultipliersInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- Malformed: two arcs with the same ends. -/
example : ¬ WellFormed
    ((2, 0, 1, [(0, 1, 1), (0, 1, 2)], [0, 0], 1) : IntegralFlowWithMultipliersInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : integralFlowWithMultipliersDec [true] = false := by
  have h : bitDecode (α := IntegralFlowWithMultipliersInstance) [true] = none := rfl
  simp [integralFlowWithMultipliersDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers
