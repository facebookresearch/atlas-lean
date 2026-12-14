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
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

/-!
# OEIS A159829

Source: https://oeis.org/A159829
Attribution: Ulrich Krug (2009). The two-summand form, stated for all k ≥ 3 at once, fails at
k = 3 (Kenta Kitamura, 2026, Lean proof at
https://github.com/KitaKen1/oeis-a159829-conjecture1-counterexample/blob/6632e626baa7f28ad14045aa7408a84178ec128d/lean/A159829Conjecture1FC.lean);
it is not stated here. L. E. Dickson, History of the Theory of Numbers, Vol. I (1999); A. Weil,
Number theory: an approach through history (1984); David Wells, Prime Numbers: The Most Mysterious
Figures in Math (2005).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA159829Wanted

/-- For every k ≥ 3, infinitely many primes have the form n^k + m^k + 1 with positive naturals n
and m. -/
def threePowerPrimesInfinite : Prop :=
  ∀ (k : ℕ) (_hk : 3 ≤ k),
    Set.Infinite {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧
      p = n ^ k + m ^ k + 1}

/-- For every k ≥ 3, infinitely many primes have the form n^k + m^k + 1 with positive naturals n
and m.

Moved from `OpenConjectures/NumberTheory/OeisA159829`. -/
public theorem_wanted threePowerPrimesInfinite_holds : threePowerPrimesInfinite
end MathlibExt.NumberTheory.OeisA159829Wanted
