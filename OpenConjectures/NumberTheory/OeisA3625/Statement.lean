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
OeisA3625: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: resolved_true; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial

namespace OpenConjectures.NumberTheory.OeisA3625







def A (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)


def conjecture : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime),
    A p ↔ Irreducible (X ^ 2 + X + 2 : (ZMod p)[X])

end OpenConjectures.NumberTheory.OeisA3625
