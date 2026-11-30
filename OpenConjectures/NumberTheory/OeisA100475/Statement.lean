/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
OeisA100475: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: mixed; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Data.Nat.Digits.Reverse
public import MathlibExt.Dynamics.EventuallyPeriodicSequence

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA100475









noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let k := a n
    if k = 0 then 0
    else Nat.reverseDigits 10 (Nat.nth Nat.Prime (k - 1))


noncomputable def aStartAt (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 =>
    let k := aStartAt x n
    if k = 0 then 0
    else Nat.reverseDigits 10 (Nat.nth Nat.Prime (k - 1))


def conjecture_with_zero : Prop :=
  True ↔ ∃ x : ℕ, x ≠ 1 ∧ MetaMathlibExt.IsUltimatelyPeriodic (aStartAt x)


def conjecture : Prop :=
  ∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ MetaMathlibExt.IsUltimatelyPeriodic (aStartAt x)

end OpenConjectures.NumberTheory.OeisA100475
