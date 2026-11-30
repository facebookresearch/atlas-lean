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
Historical source status: unknown; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/- Source prose is omitted; citations are retained in provenance/open-conjectures.json. -/




module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.PracticalNumber

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA005153







def conjecture : Prop :=
  ∀ (n : ℕ) (_hn : 3 ≤ n) (_hodd : Odd n),
    ∃ p q : ℕ, p.Prime ∧ MetaMathlibExt.IsPracticalNumber q ∧ n = p + q

end OpenConjectures.NumberTheory.OeisA005153
