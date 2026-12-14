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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.NumberTheory.FactorisationProperties
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Primitive weird numbers

Source: https://www.erdosproblems.com/470 (archived page edited 18 January 2026).
Primitive means that no proper divisor is weird. Nat.Weird uses abundance and
failure of pseudoperfection; a perfect number is pseudoperfect, so the strict
abundance convention agrees with the source's non-strict sigma inequality.
The proposition denotes the affirmative case of the infinitude question,
without asserting an answer or attributing an affirmative belief to its authors.
Original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15468):

* https://arxiv.org/abs/2207.12906
* https://doi.org/10.1016/j.jnt.2014.07.024
* https://doi.org/10.1016/j.jnt.2019.02.027
* https://en.wikipedia.org/w/index.php?oldid=1373975751
* https://en.wikipedia.org/wiki/Weird_number
* https://github.com/HowieHwong/lean-erdos-proofs/blob/40216cfee225ec5c9f122a48703e671a9f47db90/Erdos/P470.lean#L88
* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjectures/ErdosProblems/470.lean
* https://ideaexchange.uakron.edu/honors_research_projects/728/
* https://mathscinet.ams.org/mathscinet/relay-station?mr=3276337
* https://mathscinet.ams.org/mathscinet/relay-station?mr=347726
-/

namespace MathlibExt.NumberTheory.InfinitelyManyPrimitiveWeirdNumbersWanted

/-- A weird number none of whose proper divisors is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird

/-- Affirmative case of the question whether there are infinitely many primitive weird numbers. -/
def infinitely_many_primitive_weird_numbers : Prop :=
  Set.Infinite {n : ℕ | IsPrimitiveWeird n}

/-- Affirmative case of the question whether there are infinitely many primitive weird numbers.

Moved from `OpenConjectures/NumberTheory/InfinitelyManyPrimitiveWeirdNumbers`. -/
public theorem_wanted infinitely_many_primitive_weird_numbers_holds : infinitely_many_primitive_weird_numbers

end MathlibExt.NumberTheory.InfinitelyManyPrimitiveWeirdNumbersWanted
