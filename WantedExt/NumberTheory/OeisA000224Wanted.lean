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
# Square residues and odd primes

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A000224. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:
- [A000224](https://oeis.org/A000224)

Upstream mathematical credits:
- Thomas Ordowski, Jun 08 2017

OEIS entry credits: _N. J. A. Sloane_
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA000224Wanted

/-- Number of square residues modulo `n`, including zero. At `n = 0`, use the
upstream extension `1`; the conjecture only concerns `n > 1`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- Thomas Ordowski's conjecture (OEIS A000224 comment, 13 April 2025), for every n > 1: n is an odd
prime if and only if n² ≡ 1 (mod a(n)(a(n) − 1)). The comment states it for every n; at n = 1 the
modulus is 0 and the equivalence fails, so n > 1 here. -/
def oddPrimeCriterion : Prop :=
  ∀ (n : ℕ) (_hn : 1 < n),
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)]

/-- Thomas Ordowski's conjecture (OEIS A000224 comment, 13 April 2025), for every n > 1: n is an odd
prime if and only if n² ≡ 1 (mod a(n)(a(n) − 1)). The comment states it for every n; at n = 1 the
modulus is 0 and the equivalence fails, so n > 1 here.

Moved from `OpenConjectures/NumberTheory/OeisA000224`. -/
public theorem_wanted oddPrimeCriterion_holds : oddPrimeCriterion

end MathlibExt.NumberTheory.OeisA000224Wanted
