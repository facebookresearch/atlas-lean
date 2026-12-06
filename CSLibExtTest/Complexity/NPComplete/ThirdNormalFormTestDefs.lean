/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThirdNormalFormTestDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName (deps)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ThirdNormalFormTestInstance) :
    thirdNormalFormTestDec (bitEncode i) = true ↔ WellFormed i ∧ ThirdNormalFormTestFeasible i := by
  simp [thirdNormalFormTestDec, bitDecode_bitEncode]

/-- `IsThirdNormalForm` keeps the clauses of the source: every derivable `X → {a}` with `a ∉ X`
has `X` a superkey or `a` in some candidate key. -/
example (n : ℕ) (F : Finset (Cslib.Databases.FD (Fin n))) :
    IsThirdNormalForm n F ↔
      ∀ (X : Finset (Fin n)) (a : Fin n), a ∉ X → Cslib.Databases.Derives F ⟨X, {a}⟩ →
        Cslib.Databases.IsSuperkey F X ∨ ∃ K, Cslib.Databases.IsCandidateKey F K ∧ a ∈ K := by
  simp only [IsThirdNormalForm, Cslib.Databases.Is3NF, Cslib.Databases.IsPrime,
    Cslib.Databases.isSchemeKey_univ_iff, Finset.subset_univ, Finset.mem_univ, forall_const]
  rfl

/-- Under `0 → 1` the only nontrivial dependency has the key `{0}` on its left. -/
example : thirdNormalFormTestDec (bitEncode ((2, [([0], [1])]) : ThirdNormalFormTestInstance)) =
    true :=
  (dec_bitEncode _).2 (by
    unfold WellFormed ThirdNormalFormTestFeasible IsThirdNormalForm; decide)

/-- Under `0 → 1 → 2`, `1 → 2` has neither a superkey on its left nor a prime attribute on its
right. -/
example :
    WellFormed ((3, [([0], [1]), ([1], [2])]) : ThirdNormalFormTestInstance) ∧
      thirdNormalFormTestDec
        (bitEncode ((3, [([0], [1]), ([1], [2])]) : ThirdNormalFormTestInstance)) = false := by
  have h : ¬ ThirdNormalFormTestFeasible
      ((3, [([0], [1]), ([1], [2])]) : ThirdNormalFormTestInstance) := by
    unfold ThirdNormalFormTestFeasible IsThirdNormalForm; decide
  exact ⟨by unfold WellFormed; decide, by simp [thirdNormalFormTestDec, bitDecode_bitEncode, h]⟩

/-- An attribute name out of range is malformed; `deps` ignores it, so the scheme is in third
normal form. -/
example :
    ThirdNormalFormTestFeasible ((2, [([0], [5])]) : ThirdNormalFormTestInstance) ∧
      thirdNormalFormTestDec (bitEncode ((2, [([0], [5])]) : ThirdNormalFormTestInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [([0], [5])]) : ThirdNormalFormTestInstance) := by
    unfold WellFormed; decide
  exact ⟨by unfold ThirdNormalFormTestFeasible IsThirdNormalForm; decide,
    by simp [thirdNormalFormTestDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : thirdNormalFormTestDec [true] = false := by
  have h : bitDecode (α := ThirdNormalFormTestInstance) [true] = none := rfl
  simp [thirdNormalFormTestDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
