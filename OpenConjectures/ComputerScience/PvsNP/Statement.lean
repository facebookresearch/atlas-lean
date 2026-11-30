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
# Conjectures in complexity theory: P vs NP
-/
module

public import MathlibExt.Computability.Complexity

@[expose] public section

namespace OpenConjectures.ComputerScience.PvsNP

/-! Source record `FC-PvsNP`, ported from FormalConjectures
`Millennium/PvsNP.lean`. The shared bitstring encodings and definitions of
`P`, `NP`, and `coNP` live in `MathlibExt.Computability.Complexity`.
Status: P vs NP listed open (Clay Millennium Problems listing, reviewed 2026-10-05); entry also registers NP != coNP with no dated check, so entry status unknown (reviewed 2026-10-05). -/

namespace ComplexityTheory

/-- **P ≠ NP**: the complexity classes P and NP are not equal. -/
def P_ne_NP : Prop :=
  MetaMathlibExt.ComplexityTheory.P ≠ MetaMathlibExt.ComplexityTheory.NP

/-- **NP ≠ coNP**: the complexity classes NP and coNP are not equal. -/
def NP_ne_coNP : Prop :=
  MetaMathlibExt.ComplexityTheory.NP ≠ MetaMathlibExt.ComplexityTheory.coNP

end ComplexityTheory

end OpenConjectures.ComputerScience.PvsNP
