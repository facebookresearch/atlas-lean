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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Common prime divisors of binomial coefficients

Erdős and Szekeres's question: https://www.erdosproblems.com/699; [ErSz78].
For 1≤i<j≤n/2, is there a prime p≥i dividing both binomial coefficients?
This is the affirmative case of the question and supplies no answer.
The bound p≥i is non-strict: the source's stronger p>i variant has exceptions
and is not the target here. Natural n/2 is floor division.
All original mathematical URLs, bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/AllenGrahamHart/FormalConjectures-Bench/blob/482dacc4d9335240f26218cdc62032da3100392b/formalizations/erdos699/Erdos699Formalization.lean#L7679
* https://github.com/google-deepmind/formal-conjectures/blob/90d18f666eb98adec4eee4d12f1d37e30b4eb204/FormalConjectures/ErdosProblems/699.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem699Wanted

/-- For all natural numbers `n`, `i`, `j` with `1 ≤ i < j ≤ n / 2` (floor division), some prime
`p ≥ i` divides `Nat.gcd (n.choose i) (n.choose j)`: the affirmative answer to the question of Erdős
and Szekeres. -/
def binomial_pair_common_large_prime_divisor : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- For all natural numbers `n`, `i`, `j` with `1 ≤ i < j ≤ n / 2` (floor division), some prime
`p ≥ i` divides `Nat.gcd (n.choose i) (n.choose j)`: the affirmative answer to the question of Erdős
and Szekeres.

Moved from `OpenConjectures/NumberTheory/ErdosProblem699`. -/
public theorem_wanted binomial_pair_common_large_prime_divisor_holds : binomial_pair_common_large_prime_divisor

end MathlibExt.NumberTheory.ErdosProblem699Wanted
