/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.SuffixWitness

/-! # Exact-length suffix search: success, failure and length zero -/

open Cslib.Decidability

local instance instBoolEnumForSuffixTest : FinEnum Bool :=
  FinEnum.ofList [false, true] (fun v => by cases v <;> simp)

-- The successful certificate is the suffix, not the concatenated input.
example : suffixWitness List.length (fun w => w == [true, false, false, true]) [true, false]
    = some [false, true] := by decide

-- Appending one bit would work, but cannot witness this two-bit query.
example : suffixWitness List.length (fun w => w == [true, false, true]) [true, false]
    = none := by decide

-- Empty candidate and absence of a candidate are distinct.
example : suffixWitness List.length (fun w => w.isEmpty) ([] : List Bool) = some [] := by decide
example : suffixWitness List.length (fun _ => false) ([] : List Bool) = none := by decide

-- Prescribed length may depend on the input in ways other than the identity.
example : suffixWitness (fun _ => 0) (fun w => w == [true]) [true] = some [] := by decide

#print axioms Cslib.Decidability.computable_suffixWitness
#print axioms Cslib.Decidability.computablePred_exists_equalLength_suffix
