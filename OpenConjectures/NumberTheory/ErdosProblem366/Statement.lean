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
Copyright 2025 The Formal Conjectures Authors.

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
Historical source status: partially_solved; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 366
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.KFull

@[expose] public section

namespace OpenConjectures.NumberTheory.ErdosProblem366

/-! Source record `FC-ErdosProblem366`, ported from FormalConjectures
`ErdosProblems/366.lean` (`theorem erdos_366` and its `three_two`/`weaker`
variants, with the `(8, 9)` test recorded as stated) and checked against
erdosproblems.com/366. `Nat.IsKFull` is MathlibExt's; all uses are under
`n > 0`, where it agrees with the source's fullness predicate (the
`n ≠ 0` conjunct is then automatic). The upstream answer wrappers are
dropped. Status: partially solved: the main and weaker existence questions remain open,
while the historical uniqueness claim was refuted. The positive historical
claim is preserved below; its counterexample is documented but not re-encoded
as an unproved result. -/

/-- Consecutive `2`-full/`3`-full pairs (the open main question). -/
def conjectureMain : Prop :=
  ∃ n > 0, Nat.IsKFull 2 n ∧ Nat.IsKFull 3 (n + 1)

/-- The historical uniqueness claim that `(8, 9)` is the only consecutive
`3`-full/`2`-full pair (disproved). -/
def golombUniqueness : Prop :=
  ∀ n > 0, Nat.IsKFull 3 n ∧ Nat.IsKFull 2 (n + 1) → n = 8

/-- Consecutive `3`-full pairs (the open weaker variant). -/
def conjectureWeaker : Prop :=
  ∃ n > 0, Nat.IsKFull 3 n ∧ Nat.IsKFull 3 (n + 1)

end OpenConjectures.NumberTheory.ErdosProblem366
