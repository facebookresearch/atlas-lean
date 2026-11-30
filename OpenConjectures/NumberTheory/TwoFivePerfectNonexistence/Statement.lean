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

/- # No (2,5)-perfect number -/
module


public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
@[expose] public section

/-!
# (m,k)-perfect numbers

An integer `n : ℤ` is `(m,k)-perfect` if `σᵐ(n) = kn` where `σᵐ` is the mᵗʰ iterate of the
sum of divisors function.

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Superperfect_number#Generalizations)
 - [Wikipedia](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General)
-/

open ArithmeticFunction.sigma

namespace OpenConjectures.NumberTheory.TwoFivePerfectNonexistence

/-! Source record `LOP-TwoFivePerfectNonexistence`, ported from LeanOpenProblems
(fc100open:Sources/Wikipedia/Superperfectnumbers.lean; isolated 1 file(s)) with theorem-to-def
conversion only. -/

/--
An integer $n$ is $(m,k)$-perfect if $\sigma^m(n) = kn$ where $\sigma^m$ is the $m$-th iterate of
$σ$.
-/
def PerfectFor (n m k : ℕ) : Prop := Nat.iterate (fun x => σ 1 x) m n = k * n

/-- There does not exist a $(2,5)$-perfect number -/
def twoFivePerfect : Prop := ¬ ∃ n, PerfectFor n 2 5

end OpenConjectures.NumberTheory.TwoFivePerfectNonexistence
