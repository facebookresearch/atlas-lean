/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.Trunc
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

/-!
# Generalized tau at $2p$ modulo $p$

For an odd prime `p` and a natural number `n`, the residue of `τ_{2p}(n + 1)` modulo `p`
is a signed sum over pairs of pentagonal indices whose dilated degrees add up to `n`.
Frobenius reduces the power `2 * p` to the square of the series with degrees dilated by `p`.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Theorem 16 (p. 20, equation (29)).
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)(1-x^4)(1-x^5)(1-x^6)$
  etc. in seriem simplicem*, Acta Academiae Scientiarum Imperialis Petropolitanae,
  vol. 1780, part I (1783), pp. 47–55; the pentagonal number theorem.
* The reduction modulo `p` follows `generalizedTau_two_mul_prime_succ_modEq_zero` in
  `MathlibExt.NumberTheory.GeneralizedTau` and `generalizedTau_prime_pow_succ_modEq` in
  `MathlibExt.NumberTheory.GeneralizedTauPrimePower`.
-/

namespace MetaMathlibExt

open PowerSeries
open scoped Finset

-- In the degree-`n` coefficient of a square, only degrees up to `n` of each factor occur.
private theorem coeff_expand_pentagonalSeries_sq (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    coeff n (expand p hp (pentagonalSeries ℤ) ^ 2) =
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n,
        if n = p * (pentagonal r + pentagonal s) then ((r + s).negOnePow : ℤ) else 0 := by
  let F : PowerSeries ℤ :=
    ∑ r ∈ Finset.Icc (-(n : ℤ)) n, monomial (p * pentagonal r) (r.negOnePow : ℤ)
  have hF : trunc (n + 1) (expand p hp (pentagonalSeries ℤ)) = trunc (n + 1) F := by
    ext i
    simp only [coeff_trunc]
    split_ifs with hi
    · rw [coeff_expand_pentagonalSeries p hp (Nat.lt_succ_iff.mp hi)]
      simp only [F, map_sum, coeff_monomial, eq_comm (a := i)]
    · rfl
  calc
    _ = coeff n (F ^ 2) := by
      have h := Nat.lt_succ_self n
      rw [← coeff_coe_trunc_of_lt h, ← trunc_trunc_pow, hF, trunc_trunc_pow,
        coeff_coe_trunc_of_lt h]
    _ = _ := by
      simp_rw [F, pow_two, Finset.sum_mul, Finset.mul_sum, map_sum, monomial_mul_monomial,
        coeff_monomial, ← Nat.mul_add, Int.negOnePow_add, Units.val_mul]

/-- **Generalized tau function $\tau_{2p}$ modulo $p$.** Let $p$ be an odd prime, let $\tau_k$ be
the generalized tau function, and for an integer $r$ let $P(r) = r(3r - 1)/2$ be the generalized
pentagonal number. For every integer $n \ge 0$,
$$\tau_{2p}(n + 1) \equiv \sum (-1)^{r + s} \pmod p,$$
the sum running over the pairs of integers $r, s$ with $|r| \le n$, $|s| \le n$ and
$n = p\,(P(r) + P(s))$.

The paper prints the side condition as $n + 1 = p(P(r) + P(s))$, which is false: at $n = 0$ the
left side is $\tau_{2p}(1) = 1$ while that sum is empty. The identity
$\sum_{n \ge 0} \tau_{2p}(n + 1) q^n \equiv \prod_{m \ge 1} (1 - q^{pm})^2 \pmod p$ from the
paper's proof gives $n = p(P(r) + P(s))$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 16 (`integers-2024-A39-thm-16`). -/
public theorem generalizedTau_two_mul_prime_succ_modEq (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (n : ℕ) :
    generalizedTau (2 * p) (n + 1) ≡
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n,
        if n = p * (pentagonal r + pentagonal s) then ((r + s).negOnePow : ℤ) else 0
      [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (2 : ℤ) * p = ((2 * p : ℕ) : ℤ) by simp, generalizedTau_natCast,
    coeff_succ_X_mul, ← coeff_expand_pentagonalSeries_sq p hodd.pos.ne',
    ← ZMod.intCast_eq_intCast_iff]
  change Int.castRingHom (ZMod p) _ = Int.castRingHom (ZMod p) _
  rw [← coeff_map, ← coeff_map, mul_comm 2 p, pow_mul]
  simp only [map_pow, map_expand]
  rw [← map_frobenius_expand p hodd.pos.ne',
    RingHom.ext_zmod (frobenius (ZMod p) p) (RingHom.id _), map_id, id_eq]

end MetaMathlibExt
