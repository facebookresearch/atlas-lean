/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PrimeAttributeNameInstance) :
    primeAttributeNameDec (bitEncode i) = true ↔ WellFormed i ∧ PrimeAttributeNameFeasible i := by
  simp [primeAttributeNameDec, bitDecode_bitEncode]

/-- A prime attribute can be checked by enumerating the subsets of the attributes. -/
private theorem feasible_iff (i : PrimeAttributeNameInstance) :
    PrimeAttributeNameFeasible i ↔ ∃ K ∈ (Finset.univ : Finset (Finset (Fin i.1))),
      Cslib.Databases.IsCandidateKey (deps i.1 i.2.1) K ∧ ∃ a ∈ K, (a : ℕ) = i.2.2 := by
  simp [PrimeAttributeNameFeasible]

/-- `attrs` keeps only the names below `n`, and `deps` builds one dependency per pair, dropping
repeats. -/
example : attrs 2 [1, 4] = {1} ∧
    deps 2 [([0], [1]), ([0], [1])] = {⟨{0}, {1}⟩} := by
  decide

/-- Under `0 → 1` the only candidate key is `{0}`, so `0` is prime. -/
example : primeAttributeNameDec (bitEncode ((2, [([0], [1])], 0) :
    PrimeAttributeNameInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {0}, by decide, ⟨0, by simp, rfl⟩⟩

/-- Under `0 → 1` the attribute `1` lies in no candidate key. -/
example : WellFormed ((2, [([0], [1])], 1) : PrimeAttributeNameInstance) ∧
    primeAttributeNameDec (bitEncode ((2, [([0], [1])], 1) :
      PrimeAttributeNameInstance)) = false := by
  have h : ¬ PrimeAttributeNameFeasible ((2, [([0], [1])], 1) : PrimeAttributeNameInstance) := by
    rw [feasible_iff]; decide
  exact ⟨by unfold WellFormed; decide, by simp [primeAttributeNameDec, bitDecode_bitEncode, h]⟩

/-- A candidate key must be minimal: the superkey `{0, 1}` does not make `1` prime. -/
example : Cslib.Databases.IsSuperkey (deps 2 [([0], [1])]) {0, 1} ∧
    ¬ Cslib.Databases.IsCandidateKey (deps 2 [([0], [1])]) {0, 1} := by
  decide

/-- A dependency naming the attribute `5` is malformed; `deps` drops it, so `0` is still
prime. -/
example : PrimeAttributeNameFeasible ((2, [([0], [1, 5])], 0) : PrimeAttributeNameInstance) ∧
    ¬ WellFormed ((2, [([0], [1, 5])], 0) : PrimeAttributeNameInstance) :=
  ⟨⟨{0}, by decide, ⟨0, by simp, rfl⟩⟩, by unfold WellFormed; decide⟩

/-- Malformed: the queried attribute is out of range. -/
example : ¬ WellFormed ((2, [([0], [1])], 2) : PrimeAttributeNameInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : primeAttributeNameDec [true] = false := by
  have h : bitDecode (α := PrimeAttributeNameInstance) [true] = none := rfl
  simp [primeAttributeNameDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName
