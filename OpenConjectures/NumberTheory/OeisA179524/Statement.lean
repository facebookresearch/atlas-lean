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
# Binomial sums and supercongruences

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A179524. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:
- [A179524](https://oeis.org/A179524)
- Z.-W. Sun, "Open Conjectures on Congruences", arXiv preprint
  [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) [math.NT], 2009-2011.

Upstream mathematical credits:
- _Zhi-Wei Sun_, Jul 01 2010

OEIS entry credits: _Zhi-Wei Sun_, Jul 17 2010
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA179524

/-- The integer binomial sum defining the source sequence; terms above `n/2`
vanish because the second binomial coefficient is zero. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

/-- Zhi-Wei Sun, July 1, 2010. Source clause 1. -/
def splitResidueCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20])
    (x y : ℤ) (_h_sq : (p : ℤ) = x ^ 2 + 5 * y ^ 2),
    ∑ k ∈ Finset.range p, a k ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 2. -/
def doubledPrimeCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (_h_sq : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2),
    ∑ k ∈ Finset.range p, a k ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 3. -/
def inertResidueCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]),
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 4. -/
def weightedSumDivisibility : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k)

/-- Zhi-Wei Sun, July 1, 2010. Source clause 5. -/
def weightedPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2),
    (∑ k ∈ Finset.range p, ((20 * (k : ℤ) + 17) * a k)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2]

end OpenConjectures.NumberTheory.OeisA179524
