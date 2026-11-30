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
Historical source status: unknown; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Equational theories 677 vs 255 (finite case, question)
-/
module

public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace OpenConjectures.Logic.EquationalTheories677255

/-! Source record `FC-EquationalTheories677255`, ported from FormalConjectures
`Other/EquationalTheories_677_255.lean` (upstream commit a573f0b, which
replaced the two opposite finite polarities with one neutral question) and
checked against the Equational Theories project site. Problem 8.1: does
Equation 677 imply Equation 255 in every finite magma? The source's answer
wrapper is dropped per corpus convention; the project tentatively expects a
negative answer. Magmas use Mathlib's lawless `Mul`. The three solved
separations are omitted. Status: recorded as a question in the dataset; current status unknown (not independently reverified). -/

/-- Equation 255: `x = ((x * x) * x) * x`. -/
abbrev Equation255 (G : Type) [Mul G] := ∀ x : G, x = ((x * x) * x) * x

/-- Equation 677: `x = y * (x * ((y * x) * y))`. -/
abbrev Equation677 (G : Type) [Mul G] := ∀ x y : G, x = y * (x * ((y * x) * y))

/-- Problem 8.1: Equation 677 implies Equation 255 in every finite magma. -/
def finiteEquation677ImpliesEquation255 : Prop :=
  ∀ (G : Type) [Mul G], Finite G → Equation677 G → Equation255 G

end OpenConjectures.Logic.EquationalTheories677255
