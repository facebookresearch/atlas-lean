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

/- # Green Problem 58: sumset composite -/
module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import MathlibExt.NumberTheory.Composite
@[expose] public section

-- `Nat.IsComposite` is reused from `MathlibExt.NumberTheory.Composite`.

open scoped Pointwise

/-!
# Ben Green's Open Problem 58

*Reference:* [Ben Green's Open Problem
58](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8 Problem 58)
-/

namespace OpenConjectures.Combinatorics.GreenProblem58SumsetComposite

/-! Source record `LOP-GreenProblem58SumsetComposite`, ported from LeanOpenProblems
(fc100open:Sources/GreensOpenProblems/58.lean; isolated 1 file(s)) with theorem-to-def conversion
only. -/

/--
Suppose $A, B ⊆ \{1, \dots, N\}$ both have size at least $N^{0.49}$. Must the sumset $A + B$
contain a composite number?
-/
@[nolint defsWithUnderscore]
def green_58 : Prop := ∀ᶠ (N : ℕ) in Filter.atTop, ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
        (N : ℝ) ^ (0.49 : ℝ) ≤ (A.card : ℝ) →
        (N : ℝ) ^ (0.49 : ℝ) ≤ (B.card : ℝ) →
        ∃ m ∈ (A + B), m.IsComposite

end OpenConjectures.Combinatorics.GreenProblem58SumsetComposite
