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
# Odd weird numbers

Source: https://www.erdosproblems.com/470 (archived page edited 18 January 2026).
This proposition denotes the affirmative case of the question whether odd
weird numbers exist, and supplies no answer or affirmative conjectural belief.
Nat.Weird means abundant and not pseudoperfect using proper divisors.
All original mathematical URLs, bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15468):

* https://arxiv.org/abs/2207.12906
* https://arxiv.org/abs/2207.12906v1
* https://doi.org/10.1090/S0025-5718-1974-0347726-9
* https://en.wikipedia.org/w/index.php?oldid=1373975751
* https://github.com/HowieHwong/lean-erdos-proofs/blob/40216cfee225ec5c9f122a48703e671a9f47db90/Erdos/P470.lean#L88
* https://github.com/google-deepmind/formal-conjectures/blob/b82b08faa9006484021c12005ab41287fb2ffb69/FormalConjectures/ErdosProblems/470.lean
* https://ideaexchange.uakron.edu/honors_research_projects/728/
* https://mathscinet.ams.org/mathscinet/relay-station?mr=3276337
* https://mathscinet.ams.org/mathscinet/relay-station?mr=347726
-/

namespace MathlibExt.NumberTheory.OddWeirdNumberExistenceWanted

/-- Affirmative case of the question whether an odd weird natural number exists. -/
def odd_weird_number_exists : Prop :=
  ∃ n : ℕ, n.Weird ∧ Odd n

/-- Affirmative case of the question whether an odd weird natural number exists.

Moved from `OpenConjectures/NumberTheory/OddWeirdNumberExistence`. -/
public theorem_wanted odd_weird_number_exists_holds : odd_weird_number_exists

end MathlibExt.NumberTheory.OddWeirdNumberExistenceWanted
