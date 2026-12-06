/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumWienerConnectorInstance) :
    minimumWienerConnectorDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumWienerConnectorFeasible i := by
  simp [minimumWienerConnectorDec, bitDecode_bitEncode]

/-- One vertex, which is also the only query vertex, is connected with Wiener index `0`. -/
example :
    minimumWienerConnectorDec
        (bitEncode ((1, [], [0], 1) : MinimumWienerConnectorInstance)) = true := by
  have : Nonempty ((↑({0} : Finset (Fin 1)) : Set (Fin 1))) := ⟨⟨0, by simp⟩⟩
  refine (dec_bitEncode _).2 ⟨⟨by decide, ⟨fun u v => by rw [Subsingleton.elim u v]⟩, by decide,
    by decide, by decide⟩, {0}, by simp, ⟨fun u v => by rw [Subsingleton.elim u v]⟩, ?_⟩
  refine le_of_eq_of_le (b := 0) ?_ (Nat.zero_le _)
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
    simp [Subsingleton.elim x.1 y.1]

/-- A repeated query vertex is malformed. -/
example :
    minimumWienerConnectorDec
        (bitEncode ((1, [], [0, 0], 1) : MinimumWienerConnectorInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0, 0], 1) : MinimumWienerConnectorInstance) :=
    fun h => absurd h.2.2.1 (by decide)
  simp [minimumWienerConnectorDec, bitDecode_bitEncode, hw]

/-- A query vertex outside the graph, and the bound `0`, are malformed. -/
example : ¬ WellFormed ((1, [], [1], 1) : MinimumWienerConnectorInstance) ∧
    ¬ WellFormed ((1, [], [0], 0) : MinimumWienerConnectorInstance) :=
  ⟨fun h => absurd (h.2.2.2.1 1 (List.mem_singleton_self _)) (by decide),
    fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumWienerConnectorDec [true] = false := by
  have h : bitDecode (α := MinimumWienerConnectorInstance) [true] = none := rfl
  simp [minimumWienerConnectorDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
