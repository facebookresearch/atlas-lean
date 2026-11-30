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
# Erdős Problem 1059
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import MathlibExt.NumberTheory.Composite

@[expose] public section

namespace OpenConjectures.NumberTheory.ErdosProblem1059

/-! Source record `FC-ErdosProblem1059`, ported from FormalConjectures
`ErdosProblems/1059.lean` (`def IsFactorial`, `factorialsLessThanN`,
`AllFactorialSubtractionsComposite`, `theorem erdos_1059`,
`allFactorialSubtractionsComposite_101`,
`allFactorialSubtractionsComposite_211`,
`notAllFactorialSubtractionsComposite_89`, `testFactorialsLessThanN`) and
checked against erdosproblems.com/1059. The `answer` placeholder is
dropped; the upstream proof-scaffolding lemmas (equivalences) and
decidable shadows are omitted since only statement Props are conjoined.
Compositeness via MathlibExt `Nat.IsComposite`. The TIP conjunction is
split: the open infinitude question is `conjecture`; the examples at
`101` and `211`, the non-example at `89`, and the factorial list below
`100` are established companion targets. Status: open. -/

/-- `d` is a factorial. -/
def IsFactorial (d : ℕ) : Prop :=
  d ∈ Set.range Nat.factorial

/-- The factorials below `n`. -/
def factorialsLessThanN (n : ℕ) : Set ℕ :=
  { d | d < n ∧ IsFactorial d }

/-- Every factorial subtraction from `n` is composite. -/
def AllFactorialSubtractionsComposite (n : ℕ) : Prop :=
  ∀ d ∈ factorialsLessThanN n, (n - d).IsComposite

/-- Infinitely many primes with all factorial subtractions composite
(open). -/
def conjecture : Prop :=
  Set.Infinite {p | p.Prime ∧ AllFactorialSubtractionsComposite p}

/-- The example at `101` (established). -/
def example101 : Prop :=
  AllFactorialSubtractionsComposite 101

/-- The example at `211` (established). -/
def example211 : Prop :=
  AllFactorialSubtractionsComposite 211

/-- The non-example at `89` (established). -/
def nonExample89 : Prop :=
  ¬ AllFactorialSubtractionsComposite 89

/-- The factorials below `100` (established). -/
def factorialsBelow100 : Prop :=
  factorialsLessThanN 100 = {1, 2, 6, 24}

end OpenConjectures.NumberTheory.ErdosProblem1059
