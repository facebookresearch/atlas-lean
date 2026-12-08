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
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Scholz–Brauer's addition-chain bound

Source: https://en.wikipedia.org/wiki/Addition_chain, archived revision
https://en.wikipedia.org/w/index.php?oldid=1357354705.
Also https://en.wikipedia.org/wiki/Scholz_conjecture,
https://mathworld.wolfram.com/ScholzConjecture.html.
An addition chain begins at1, is strictly increasing, and each later value is
a sum of two earlier entries; equal summands are permitted. The length counts
additions, not entries. The minimum is modeled by the infimum of realised step
counts. At n=0 the set is empty and the totalized infimum is0; the target uses
positive n, where a straight chain guarantees nonempty realisations.
Full original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.ScholzBrauerConjecture

/-- A strictly increasing addition chain starting at one; repeated summands are permitted. -/
def IsAdditionChain (c : List ℕ) : Prop :=
  c.head? = some 1 ∧ c.Pairwise (· < ·) ∧
    ∀ x ∈ c, x ≠ 1 → ∃ y ∈ c, ∃ z ∈ c, x = y + z

/-- Minimal addition-step count ending at n; zero is outside the source domain. -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ c : List ℕ,
    IsAdditionChain c ∧ c.getLast? = some n ∧ c.length = r + 1}

/-- The Scholz–Brauer conjecture: for every positive natural n,
`additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n`. -/
def scholz_brauer_addition_chain_bound : Prop :=
  ∀ n : ℕ, 0 < n → additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

end OpenConjectures.NumberTheory.ScholzBrauerConjecture
