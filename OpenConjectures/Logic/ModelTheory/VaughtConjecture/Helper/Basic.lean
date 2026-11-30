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
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Countable models up to isomorphism
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Bundled
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

namespace OpenConjectures.Logic.ModelTheory.VaughtConjecture

open FirstOrder.Language

/-- The number of countable models of some `L`-theory `T`, up to
isomorphism. Inlined from the pinned FormalConjectures formalization. -/
noncomputable def numberOfCountableModels {L : FirstOrder.Language}
    (T : L.Theory) : Cardinal :=
  Cardinal.mk (Quotient (Setoid.comap
    (fun (model : {mt : T.ModelType // Countable mt.Carrier}) ↦
    CategoryTheory.Bundled.mk model.val.Carrier model.val.struc)
    equivSetoid))

end OpenConjectures.Logic.ModelTheory.VaughtConjecture
