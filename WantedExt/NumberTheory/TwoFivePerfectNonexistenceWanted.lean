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

public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Iterated perfect numbers

Wikipedia's List of unsolved problems in mathematics poses a neutral existence
question in revision 1389111916:
https://en.wikipedia.org/w/index.php?oldid=1389111916.
OEIS A272930 (https://oeis.org/A272930) gives the least-witness convention.
Its 22 January 2019 comment records that Franklin T. Adams-Watters had previously
conjectured a nonzero witness for every positive multiplier, before restating
this as a question. That earlier conjecture favors existence for multiplier 5.
A098223 (https://oeis.org/A098223) reports no such value below 5 * 10^11;
this finite search bound is evidence, not a proof of nonexistence.

This closed proposition selects the negative answer to Wikipedia's neutral
existence question. It does not represent a nonexistence consensus, and no
answer is proved or asserted true here. The positive input restriction comes
from the source definition of iterated perfection, also in
https://oeis.org/A019278. The arithmetic helper remains total at zero.
Source bibliography, original credits and earlier references remain in
SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15490):

* https://en.wikipedia.org/w/index.php?oldid=1365374288
* https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General
* https://en.wikipedia.org/wiki/Superperfect_number#Generalizations
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/Superperfect.twoFivePerfect.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/Wikipedia/Superperfectnumbers.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/Wikipedia/Superperfectnumbers.lean
-/

namespace MathlibExt.NumberTheory.TwoFivePerfectNonexistenceWanted

/-- The m-th iterate of the sum-of-divisors function σ sends n to k * n. This is defined for every
natural n; at n = 0 it holds for all m and k, since σ 0 = 0, so (m, k)-perfection, which is for
positive n, needs 0 < n as well. -/
def divisorSumIterateEqualsMultiple (n m k : ℕ) : Prop :=
  (fun x => ArithmeticFunction.sigma 1 x)^[m] n = k * n

/-- There is no positive integer n with σ(σ(n)) = 5n, where σ is the sum of divisors: the negative
answer to the open question "Do any (2, 5)-perfect numbers exist?" (Wikipedia, List of unsolved
problems in mathematics, revision 1389111916). -/
def no_positive_two_five_perfect_number : Prop :=
  ¬ ∃ n : ℕ, 0 < n ∧ divisorSumIterateEqualsMultiple n 2 5

/-- There is no positive integer n with σ(σ(n)) = 5n, where σ is the sum of divisors: the negative
answer to the open question "Do any (2, 5)-perfect numbers exist?" (Wikipedia, List of unsolved
problems in mathematics, revision 1389111916).

Moved from `OpenConjectures/NumberTheory/TwoFivePerfectNonexistence`. -/
public theorem_wanted no_positive_two_five_perfect_number_holds : no_positive_two_five_perfect_number

end MathlibExt.NumberTheory.TwoFivePerfectNonexistenceWanted
