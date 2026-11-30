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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/- # Green Problem 61: squares sumset size -/
module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Basic
@[expose] public section

/-!
# Ben Green's Open Problem 61

*Reference:* [Ben Green's Open Problem
61](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8 Problem 61)

This problem was originally considered by Erdős and Newman.
-/

open scoped Pointwise Topology
open Filter

namespace OpenConjectures.Combinatorics.GreenProblem61SquaresSumsetSize

/-! Source record `LOP-GreenProblem61SquaresSumsetSize`, ported from LeanOpenProblems
(fc100open:Sources/GreensOpenProblems/61.lean; isolated 1 file(s)) with theorem-to-def conversion
only. -/

-- TODO(Paul-Lez): add the other two results

/--
Suppose that $A + A$ contains the first $n$ squares. Is $|A| \geq n^{1 - o(1)}$?

It is known that necessarily $|A| \geq n^{2/3 - o(1)}$, whilst in the other direction there do
exist such $A$ with $|A| \ll_C n / \log^C n$ for any $C$.
-/
@[nolint defsWithUnderscore]
def green_61 : Prop := ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
        ∀ n : ℕ, n ≥ 1 → ∀ (A : Finset ℕ),
          (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A →
            (n : ℝ) ^ (1 - f n) ≤ A.card

end OpenConjectures.Combinatorics.GreenProblem61SquaresSumsetSize
