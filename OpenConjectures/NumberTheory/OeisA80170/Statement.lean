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
OeisA80170: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: resolved_true; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA80170








def GCDCondition (k : ℕ) : Prop :=
  (Finset.range k).gcd (fun i => Nat.choose ((i + 2) * k) k) = 1


def PrimePowerCondition (k : ℕ) : Prop :=
  let P := ((Nat.divisors k).filter IsPrimePow).max.getD 0
  k / P > P

set_option linter.unusedVariables false in



def gcdCondition_iff_primePowerCondition (k : ℕ) (hk : 2 ≤ k) : Prop :=
  GCDCondition k ↔ PrimePowerCondition (k + 1)


def gcdCondition_iff_primePowerCondition_all : Prop :=
  ∀ (k : ℕ), 2 ≤ k → (GCDCondition k ↔ PrimePowerCondition (k + 1))

end OpenConjectures.NumberTheory.OeisA80170
