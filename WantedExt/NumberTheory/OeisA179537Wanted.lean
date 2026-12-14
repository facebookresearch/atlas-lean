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
Mathematical source: https://oeis.org/A179537. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:
- [A179537](https://oeis.org/A179537)
- Z.-W. Sun, "Open Conjectures on Congruences", arXiv preprint
  [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) [math.NT], 2009-2011.

Upstream mathematical credits:
- _Zhi-Wei Sun_, Jul 17 2010

OEIS entry credits: _Zhi-Wei Sun_, Jul 18 2010
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179537Wanted

/-- a(n) = ∑_{k=0}^{n} C(n,k)² C(n−k,k)² (−16)^k, the sequence OEIS A179537. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k

/-- Zhi-Wei Sun, July 17, 2010. Source clause 1: for every prime p with (p/7) = 1 and all integers
x, y with p = x² + 7y², ∑_{k<p} (−1)^k a(k) ≡ 4x² − 2p (mod p²). -/
def splitPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ (_h_leg : legendreSym 7 p = 1)
      (x y : ℤ) (_h_sq : (p : ℤ) = x ^ 2 + 7 * y ^ 2),
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡
      4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 17, 2010. Source clause 1: for every prime p with (p/7) = 1 and all integers
x, y with p = x² + 7y², ∑_{k<p} (−1)^k a(k) ≡ 4x² − 2p (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem_wanted splitPrimeCongruence_holds : splitPrimeCongruence

/-- Zhi-Wei Sun, July 17, 2010. Source clause 2: for every prime p with (p/7) = −1, ∑_{k<p} (−1)^k
a(k) ≡ 0 (mod p²). -/
def inertPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ (_h_leg : legendreSym 7 p = -1),
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 17, 2010. Source clause 2: for every prime p with (p/7) = −1, ∑_{k<p} (−1)^k
a(k) ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem_wanted inertPrimeCongruence_holds : inertPrimeCongruence

/-- Zhi-Wei Sun, July 17, 2010. Source clause 3: for every n ≥ 1, n divides ∑_{k<n} (42k + 37)(−1)^k
a(k). -/
def weightedSumDivisibility : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)

/-- Zhi-Wei Sun, July 17, 2010. Source clause 3: for every n ≥ 1, n divides ∑_{k<n} (42k + 37)(−1)^k
a(k).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem_wanted weightedSumDivisibility_holds : weightedSumDivisibility

/-- Zhi-Wei Sun, July 17, 2010. Source clause 4: for every prime p, ∑_{k<p} (42k + 37)(−1)^k a(k) ≡
p(21(p/7) + 16) (mod p²), with (p/7) the Legendre symbol (0 at p = 7). -/
def weightedPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 17, 2010. Source clause 4: for every prime p, ∑_{k<p} (42k + 37)(−1)^k a(k) ≡
p(21(p/7) + 16) (mod p²), with (p/7) the Legendre symbol (0 at p = 7).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem_wanted weightedPrimeCongruence_holds : weightedPrimeCongruence

end MathlibExt.NumberTheory.OeisA179537Wanted
