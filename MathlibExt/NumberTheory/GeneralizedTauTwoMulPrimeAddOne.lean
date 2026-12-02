/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

/-!
# Generalized tau at $2p + 1$ modulo $p$

For an odd prime `p` and a natural number `n`, the residue of `τ_{2p+1}(n+1)` modulo `p`
is the signed count of triples of pentagonal indices in `[-n, n]` whose weighted degrees
sum to `n`, with weights `1`, `p`, and `p`. The degree is `n`, as in the generating-series
calculation in the source's proof, rather than `n + 1` as printed in its statement.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Theorem 17, pp. 21–22.
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)(1-x^4)(1-x^5)(1-x^6)$
  etc. in seriem simplicem*, Acta Academiae Scientiarum Imperialis Petropolitanae,
  vol. 1780, part I (1783), pp. 47–55; the pentagonal number theorem.
* The Frobenius step follows `generalizedTau_two_mul_prime_succ_modEq_zero` in
  `MathlibExt.NumberTheory.GeneralizedTau` and the Frobenius coefficient reduction in
  `MathlibExt.NumberTheory.RamanujanTauModNineteen` for
  `ramanujanTau_succ_modEq_pentagonal_tau_five`.
-/

namespace MetaMathlibExt

open PowerSeries
open scoped Finset

-- Only coefficients up to degree `n` of the three factors can contribute.
private theorem coeff_pentagonal_mul_expand_sq (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    coeff n (pentagonalSeries ℤ * expand p hp (pentagonalSeries ℤ) ^ 2) =
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n, ∑ t ∈ Finset.Icc (-(n : ℤ)) n,
        if n = pentagonal r + p * (pentagonal s + pentagonal t) then
          ((r + s + t).negOnePow : ℤ)
        else 0 := by
  let S (d : ℕ) : PowerSeries ℤ :=
    ∑ r ∈ Finset.Icc (-(n : ℤ)) n, monomial (d * pentagonal r) (r.negOnePow : ℤ)
  have hS (d : ℕ) (hd : d ≠ 0) (j : ℕ) (hj : j ≤ n) :
      coeff j (expand d hd (pentagonalSeries ℤ)) = coeff j (S d) := by
    rw [coeff_expand_pentagonalSeries d hd hj]
    simp only [S, map_sum, coeff_monomial]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  have hOne (j : ℕ) (hj : j ≤ n) : coeff j (pentagonalSeries ℤ) = coeff j (S 1) := by
    simpa only [expand_one_apply] using hS 1 one_ne_zero j hj
  have mul_congr_coeff {a b c d : PowerSeries ℤ}
      (hac : ∀ j ≤ n, coeff j a = coeff j c) (hbd : ∀ j ≤ n, coeff j b = coeff j d)
      (j : ℕ) (hj : j ≤ n) : coeff j (a * b) = coeff j (c * d) := by
    simp only [coeff_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hac _ ((Nat.le_of_lt_succ (Finset.Nat.antidiagonal.fst_lt hk)).trans hj),
      hbd _ ((Nat.le_of_lt_succ (Finset.Nat.antidiagonal.snd_lt hk)).trans hj)]
  calc
    _ = coeff n (S 1 * (S p) ^ 2) := by
      rw [pow_two, pow_two]
      exact mul_congr_coeff hOne (mul_congr_coeff (hS p hp) (hS p hp)) n le_rfl
    _ = _ := by
      simp_rw [S, pow_two, Finset.sum_mul, Finset.mul_sum, map_sum,
        monomial_mul_monomial, coeff_monomial, one_mul, Nat.mul_add, Int.negOnePow_add,
        Units.val_mul, mul_assoc]

/-- **Generalized tau at $2p + 1$ modulo $p$.** Let $p$ be an odd prime and $n$ a natural number,
and for an integer $j$ let $P(j) = j(3j - 1)/2$ be the generalized pentagonal number. Then
$\tau_{2p + 1}(n + 1)$ is congruent modulo $p$ to the sum of $(-1)^{r + s + t}$ over the triples
of integers $(r, s, t)$ with $-n \le r, s, t \le n$ and $n = P(r) + p(P(s) + P(t))$.

The record prints the condition as $n + 1 = P(r) + p(P(s) + P(t))$; that is false, and the
proof's identity $\sum \tau_{2p+1}(n + 1) q^n \equiv \prod (1 - q^m)(1 - q^{pm})^2 \pmod{p}$
gives the index $n$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 17 (`integers-2024-A39-thm-17`). -/
public theorem generalizedTau_two_mul_prime_add_one_succ_modEq (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (n : ℕ) :
    generalizedTau (2 * p + 1) (n + 1) ≡
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n, ∑ t ∈ Finset.Icc (-(n : ℤ)) n,
        if n = pentagonal r + p * (pentagonal s + pentagonal t) then
          ((r + s + t).negOnePow : ℤ)
        else 0 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (2 : ℤ) * p + 1 = ((2 * p + 1 : ℕ) : ℤ) by simp, generalizedTau_natCast,
    coeff_succ_X_mul, ← coeff_pentagonal_mul_expand_sq p hodd.pos.ne',
    ← ZMod.intCast_eq_intCast_iff]
  change Int.castRingHom (ZMod p) _ = Int.castRingHom (ZMod p) _
  rw [← coeff_map, ← coeff_map]
  apply congrArg (coeff n)
  -- Frobenius is the identity on the coefficients and dilates the degrees by `p`.
  rw [pow_succ', mul_comm 2 p, pow_mul]
  simp only [map_mul, map_pow, map_expand]
  rw [← map_frobenius_expand p hodd.pos.ne', ZMod.frobenius_zmod, map_id, id_eq]

end MetaMathlibExt
