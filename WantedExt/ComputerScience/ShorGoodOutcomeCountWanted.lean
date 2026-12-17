/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Counting good outcomes of Shor period finding — wishlist

This file records the counting step of Shor's period-finding analysis as a `theorem_wanted`
declaration: per-outcome lower bounds on the `φ(r) * r` outcomes `(c_d, x ^ k)` yield the lower
bound `c₀ * φ(r) / r` on the probability that the measured `c` is good for some `d` coprime
to `r`.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Shor

/-- **Counting good outcomes of Shor period finding.** Let `N ≥ 2`, let `x` be a unit modulo `N`
of order `r`, and let `q = 2 ^ L` with `N ^ 2 ≤ q < 2 * N ^ 2`. For each `d < r` coprime to `r`,
let `cd d` be a measurement outcome nearest to `d * q / r` (`hnear`: `2 * |r * cd d - d * q| ≤ r`
in `ℤ`). If every outcome `(cd d, x ^ k)` with such `d` and `k < r` has probability at least
`c₀ / r ^ 2`, then the measured `c` is good for some `d < r` coprime to `r` (meaning
`2 * |r * c - d * q| ≤ r`) with probability at least `c₀ * φ(r) / r`: the `φ(r) * r` outcomes are
distinct, since consecutive values `d * q / r` are more than `2` apart and the powers `x ^ k`
are distinct for `k < r`, so their probabilities sum to at least `φ(r) * r * (c₀ / r ^ 2)`.

The outcome distribution is any nonnegative mass function `p`; only nonnegativity is used, so no
normalization is assumed. The goodness witness `d` is taken in range (`d < r`), as in the proof,
where each `cd d` is good for its own `d`.

Source: P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer*, SIAM J. Comput. 26 (1997), 1484–1509, Section 5;
https://arxiv.org/abs/quant-ph/9508027 (for sufficiently large `n`, each state `|c, x^k⟩` with
`|r * c - d * q| ≤ r / 2` is observed with probability at least `1 / (3 * r ^ 2)`; the count of
such states). -/
theorem_wanted good_outcome_count
    {N q r : ℕ} [NeZero N] (x : (ZMod N)ˣ) (hN : 2 ≤ N)
    (hr : orderOf x = r) {L : ℕ} (hq2 : q = 2 ^ L)
    (hqlo : N ^ 2 ≤ q) (hqhi : q < 2 * N ^ 2)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (cd : ℕ → Fin q)
    (hnear : ∀ d : ℕ, d < r → d.Coprime r →
      2 * |(r : ℤ) * ((cd d : ℕ) : ℤ) - (d : ℤ) * (q : ℤ)| ≤ (r : ℤ))
    (p : Fin q × ZMod N → ℝ) (hp : ∀ o, 0 ≤ p o)
    (hbound : ∀ d k : ℕ, d < r → d.Coprime r → k < r →
      c₀ / (r : ℝ) ^ 2 ≤ p (cd d, (x : ZMod N) ^ k)) :
    c₀ * (Nat.totient r : ℝ) / (r : ℝ) ≤
      ∑ c ∈ Finset.univ.filter (fun c : Fin q =>
        ∃ d ∈ Finset.range r, d.Coprime r ∧
          2 * |(r : ℤ) * ((c : ℕ) : ℤ) - (d : ℤ) * (q : ℤ)| ≤ (r : ℤ)),
      ∑ y : ZMod N, p (c, y)

end Cslib.Shor

end
