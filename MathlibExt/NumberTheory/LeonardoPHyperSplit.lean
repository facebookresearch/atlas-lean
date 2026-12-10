/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IncompleteLeonardoP
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPTilings
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.NumberTheory.LeonardoPFibonacciSum
import MathlibExt.NumberTheory.Recurrences.SuperLeonardoPBinomial
import Mathlib.Tactic.Ring

/-!
# Splitting Leonardo `p`-numbers at the hyper order

For `p ≥ 1`, `n > p` and `k ≥ 1`, the complete Leonardo `p`-number at `n + (p + 1) * k`
splits into the incomplete number of order `k - 1`, the hyper number of order `k` at `n`,
and a binomial correction. The proof splits the complete binomial sum at `k`.

## References

* Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo p-Numbers and
  Lucas-Leonardo p-Numbers*, INTEGERS 25 (2025), Article A57, pp. 1–17, Proposition 11
  (pp. 9–10), Proposition 3, and displays (4) and (12).
  https://math.colgate.edu/~integers/z57/z57.pdf
* Elif Tan and Ho-Hon Leung, *On Leonardo p-Numbers*, INTEGERS 23 (2023), Article A7,
  pp. 1–11, Theorem 1 and Definition 2 (the ordinary and incomplete formulas).
  https://math.colgate.edu/~integers/x7/x7.pdf
* Nassima Belaggoun and Hacène Belbachir, *Hyper-Leonardo p-numbers and associated norms*,
  Contributions to Mathematics 9 (2024), pp. 46–55, Proposition 2.1 (the hyper binomial formula)
  and Theorem 2.2 (p. 48), which proves the same split for `n ≥ 0` and `k ≥ 1` using
  equations (3) and (5).
  https://doi.org/10.47443/cm.2023.071
* Kantaphon Kuhapatanakul and Pongpol Ruankong, *On generalized Leonardo p-numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.4.6, pp. 1–10, Theorem 2.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.pdf
* Clemens Schütz and Kristian Kelly, *An Explicit Formula for Supergeneralized Leonardo p-numbers*,
  Journal of Integer Sequences 28 (2025), Article 25.8.2, pp. 1–14, Theorem 8 (Kuhapatanakul).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Schutz/schutz3.pdf
* The tail reindexing follows the analogous step for `hyperLucasLeonardoP_eq` in
  `MathlibExt.NumberTheory.LucasLeonardoPHyperIncomplete`:
  https://github.com/facebookresearch/atlas-lean/pull/13560
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.LeonardoPWanted

/-- **Leonardo p-numbers split into incomplete and hyper parts.** For natural numbers $p \ge 1$,
$n > p$ and $k \ge 1$, let $N = n + (p + 1)k$. Then
$$
\mathcal{L}_{p,N} = \mathcal{L}_{p,N}(k - 1) + \mathcal{L}^{(k)}_{p,n} + p \binom{n + k}{k},
$$
where $\mathcal{L}_{p,N}$ is the Leonardo $p$-number (the generalized Leonardo $p$-numbers with
additive constant $p$: $\mathcal{L}_{p,m} = 1$ for $m \le p$ and
$\mathcal{L}_{p,m} = \mathcal{L}_{p,m-1} + \mathcal{L}_{p,m-p-1} + p$ for $m > p$),
$\mathcal{L}_{p,N}(k - 1)$ is the incomplete Leonardo $p$-number and $\mathcal{L}^{(k)}_{p,n}$ is
the hyper Leonardo $p$-number.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 11. -/
public theorem leonardoPK_eq_incomplete_add_hyper (p n k : ℕ) (hp : 1 ≤ p)
    (hn : p < n) (hk : 1 ≤ k) :
    leonardoPK p p (n + (p + 1) * k) =
      incompleteLeonardoP p (n + (p + 1) * k) (k - 1) + hyperLeonardoP p n k +
        p * ((n + k).choose k : ℤ) := by
  -- The algebraic split works also at shorter lengths; retain the source's range.
  have _ := hn
  let N := n + (p + 1) * k
  change leonardoPK p p N = incompleteLeonardoP p N (k - 1) + hyperLeonardoP p n k + _
  have hdiv : N / (p + 1) + 1 = k + (n / (p + 1) + 1) := by
    dsimp only [N]
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos p)]
    ac_rfl
  -- Subtracting the common `k * p` gives the upper index in the hyper sum.
  have htail : (∑ i ∈ Finset.range (n / (p + 1) + 1), ((N - (k + i) * p).choose (k + i) : ℤ)) =
      ∑ i ∈ Finset.range (n / (p + 1) + 1), ((n + k - p * i).choose (i + k) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htop : N - (k + i) * p = n + k - p * i := by
      dsimp only [N]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm p k, Nat.mul_comm p i]
      omega
    rw [htop, Nat.add_comm k i]
  rw [leonardoPK_eq p p N hp hp, fibonacciP_succ_eq_sum_choose p N hp, Nat.cast_sum,
    hdiv, Finset.sum_range_add, htail, incompleteLeonardoP, hyperLeonardoP, Nat.sub_add_cancel hk]
  simp only [Nat.mul_comm p]
  ring

end MetaMathlibExt
