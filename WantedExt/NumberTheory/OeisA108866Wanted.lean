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
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
NOTICE.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

/-
# A numerator criterion for primality

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A108866. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:


OEIS entry credits: _N. J. A. Sloane_, Jul 12 2005
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA108866Wanted

/-- The rational expression `-2/n + ∑ k=1..n, 2^k/k`. Its value at zero is the
upstream totalized extension `0`; the source criterion concerns only `n > 3`. -/
def numeratorExpression (n : ℕ) : ℚ :=
  if 0 < n then
    -2 / (n : ℚ) + ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
  else 0

/-- For n > 0, `numeratorExpression n = −2/n + ∑_{k=1}^{n} 2^k/k`. -/
theorem numeratorExpression_eq (n : ℕ) (hn : 0 < n) :
    numeratorExpression n =
      -2 / (n : ℚ) + ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ) := by
  simp only [numeratorExpression, ite_eq_left hn]

/-- Thomas Ordowski's conjecture (OEIS A108866 comment, 2 March 2020): for every n > 3, the reduced
numerator (`Rat.num`) of −2/n + ∑_{k=1}^{n} 2^k/k is divisible by n² if and only if n is prime. -/
def numeratorPrimeCriterion : Prop :=
  ∀ (n : ℕ) (_hn : 3 < n),
    (numeratorExpression n).num ≡ 0 [ZMOD (n : ℤ) ^ 2] ↔ n.Prime

/-- Thomas Ordowski's conjecture (OEIS A108866 comment, 2 March 2020): for every n > 3, the reduced
numerator (`Rat.num`) of −2/n + ∑_{k=1}^{n} 2^k/k is divisible by n² if and only if n is prime.

Moved from `OpenConjectures/NumberTheory/OeisA108866`. -/
public theorem_wanted numeratorPrimeCriterion_holds : numeratorPrimeCriterion

end MathlibExt.NumberTheory.OeisA108866Wanted
