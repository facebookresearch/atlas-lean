/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The maximum length for Ducci sequences on `ℤ_m^n` when `n` is even

Statements from Mark L. Lewis and Shannon M. Tefft, "The
Maximum Length for Ducci Sequences on `ℤ_m^n` when `n`
is Even", *INTEGERS* 26 (2026), Article A17
(<https://math.colgate.edu/~integers/aa17/aa17.pdf>).

The Ducci map on `ℤ_m^n` is `D(x)_i = x_i + x_{i+1}`
(indices cyclically); `ducciCoeff n r s` is the paper's
coefficient `a_{r,s}` of `x_s` in the first entry of
`D^r(x)`, i.e. `∑_{j ≡ s-1 (mod n)} C(r, j)` (equal to
`C(r, s-1)` for `r < n`, as the paper notes). Lemma 2 is
stated with upper index `p^k - p^{k-1}`: the extracted
`p^k - p^{k-1} - 1` gives binomial coefficients that are
never `0 mod p` on the checked grid, while with
`p^k - p^{k-1}` the stated case values hold for all
checked `p, k` and `j ≤ p^k - p^{k-1}` (it is the
Lucas-theorem computation); the range hypothesis is
necessary, since for `j` above the upper index the
binomial coefficient vanishes while the case value does
not (e.g. `p = 3`, `k = 2`, `j = 9`).
All statements were verified numerically (binomial
congruences for `p ≤ 7`; the predecessor criterion by
brute force for `m ∈ {2, 3, 4, 6}`, `n ∈ {2, 4}`).
Theorem 1 uses the paper's Definition 1 and Section 1:
`L_m(n) = Len(0, …, 0, 1)`, the least `α` such that
`D^{α+β}(u) = D^α(u)` for some `β ≥ 1`
(`ducciMaxLength`).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.DucciSequence
public import MathlibExt.NumberTheory.DucciCoefficientReduction
public import MathlibExt.NumberTheory.DucciCoefficientVanishing

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.DucciWanted

/-- **Theorem 1 (1)**: for even `n` and `m ≥ 2` with
`gcd(n, m) = 1`, `L_m(n) = 1`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 1 (`integers-2026-A17-thm-1`). The
hypothesis `m ≥ 2` is added: for `m = 1` the basic tuple
is `0`, already in its cycle, so `L_1(n) = 0`. -/
theorem_wanted ducciMaxLength_eq_one_of_coprime (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (hm : 2 ≤ m) (hnm : Nat.Coprime n m) :
    ducciMaxLength m n = 1

/-- **Theorem 1 (3)**: for even `n = p^k n₁` and
`m = p^l m₁` with `p` prime, `k, l ≥ 1`,
`gcd(n₁, m₁) = 1` and `p ∤ n₁, m₁`,
`L_m(n) ≤ p^{k-1} (l (p - 1) + 1)`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 3 (`integers-2026-A17-thm-1`). -/
theorem_wanted ducciMaxLength_le_prime_pow (m n p k l n₁ m₁ : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l) (hn₁ : n = p ^ k * n₁) (hm₁ : m = p ^ l * m₁)
    (hcop : Nat.Coprime n₁ m₁) (hpn : ¬ p ∣ n₁) (hpm : ¬ p ∣ m₁) :
    ducciMaxLength m n ≤ p ^ (k - 1) * (l * (p - 1) + 1)

end MathlibExt.NumberTheory.DucciWanted
