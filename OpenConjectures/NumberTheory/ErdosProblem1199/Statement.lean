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
# Erdős Problem 1199
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Basic

@[expose] public section

open Pointwise

namespace OpenConjectures.NumberTheory.ErdosProblem1199

/-! Source record `FC-ErdosProblem1199`, ported from FormalConjectures
`ErdosProblems/1199.lean` (`theorem erdos_1199` and the three-colour
variant) and checked against erdosproblems.com/1199. The two-colour
question (Owings [Ow74]) is the open target `twoColour`; the
three-colour refutation (Hindman [Hi79]) is the unregistered companion
`hindmanThreeColour`. Status: open (main). -/

/-- Monochromatic infinite sumsets in two-colourings (open). -/
def twoColour : Prop :=
  ∀ (color : ℕ → Fin 2), ∃ (A : Set ℕ),
    A.Infinite ∧ ∀ n ∈ (A + A), ∀ m ∈ (A + A), color n = color m

/-- The three-colour refutation (established by Hindman; companion). -/
def hindmanThreeColour : Prop :=
  ∃ (color : ℕ → Fin 3), ∀ (A : Set ℕ),
    A.Infinite → ∃ n ∈ (A + A), ∃ m ∈ (A + A), color n ≠ color m

end OpenConjectures.NumberTheory.ErdosProblem1199
