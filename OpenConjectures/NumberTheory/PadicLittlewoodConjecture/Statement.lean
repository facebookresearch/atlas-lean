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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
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

/- # p-adic Littlewood conjecture -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

-- Inlined helpers from formal-conjectures `FormalConjecturesForMathlib/Data/Real/NearestInt.lean`
-- @67338a15;
-- dependency of the ported statement, not part of it.
section

/-- The distance `|x - round x|` from `x` to the nearest integer. -/
noncomputable def distToNearestInt (x : ℝ) : ℝ := |x - round x|

end

/-!
# Littlewood conjectures

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Littlewood_conjecture)
- [Bernard Mathan and Olivier Touli´e, *Problem`emes diophantiens simultan´es*][mathantoilie2004]
-/

open Filter

namespace OpenConjectures.NumberTheory.PadicLittlewoodConjecture

/-! Source record `LOP-PadicLittlewoodConjecture`, ported from LeanOpenProblems
(fc100open:Sources/Wikipedia/LittlewoodConjecture.lean; isolated 1 file(s)) with theorem-to-def
conversion only. -/

-- TODO(mercuris): This is a norm on ℝ/ℤ, show this?

set_option linter.unusedVariables false in
/--
For real number $\alpha$ and prime $p$,
$$
  \liminf_{n \to\infty} n |n|_{p}\||n\alpha\|| = 0
$$
where $\||x\|| := \min(|x - \lfloor x \rfloor|, |x - \lceil x \rceil|)$ is the distance
to the nearest integer, and $|x|_{p}$ is the $p$-adic norm.
-/
@[nolint defsWithUnderscore unusedArguments]
def padic_littlewood_conjecture (α : ℝ) (p : ℕ) (hp : p.Prime) : Prop :=
  atTop.liminf (fun (n : ℕ) ↦ n * padicNorm p n * distToNearestInt (n * α)) = 0

end OpenConjectures.NumberTheory.PadicLittlewoodConjecture
