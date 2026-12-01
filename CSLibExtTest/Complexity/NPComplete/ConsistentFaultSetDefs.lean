/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsistentFaultSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : ConsistentFaultSetInstance) :
    consistentFaultSetDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsistentFaultSetFeasible i := by
  simp [consistentFaultSetDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConsistentFaultSetInstance)
    (h : ¬ WellFormed i) : consistentFaultSetDec (bitEncode i) = false := by
  simp [consistentFaultSetDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : consistentFaultSetDec [true] = false := by
  have h : bitDecode (α := ConsistentFaultSetInstance) [true] = none := rfl
  simp [consistentFaultSetDec, h]

/-- Unit `0` reports unit `1` fault-free: the empty fault set is consistent. -/
example : consistentFaultSetDec (bitEncode (2, [((0, 1), false)], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, ∅, by decide, by decide⟩

/-- A faulty tester's outcome is unconstrained: with `F = {0}` the report on unit `1` does not
matter. -/
example : ConsistentFaultSetFeasible (2, [((0, 1), true)], 1) := ⟨{0}, by decide, by decide⟩

/-- A fault-free tester reporting a fault rules out the empty fault set. -/
example : ¬ (∀ e ∈ [(((0, 1), true) : (ℕ × ℕ) × Bool)], ∀ (h1 : e.1.1 < 2) (h2 : e.1.2 < 2),
    (⟨e.1.1, h1⟩ : Fin 2) ∉ (∅ : Finset (Fin 2)) →
      ((⟨e.1.2, h2⟩ : Fin 2) ∈ (∅ : Finset (Fin 2)) → e.2 = true) ∧
        ((⟨e.1.2, h2⟩ : Fin 2) ∉ (∅ : Finset (Fin 2)) → e.2 = false)) := by decide

/-- A unit testing itself is malformed, so the instance is rejected. -/
example : consistentFaultSetDec (bitEncode (2, [((0, 0), false)], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet
