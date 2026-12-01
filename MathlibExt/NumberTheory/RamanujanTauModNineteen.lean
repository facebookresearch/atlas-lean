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
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

/-!
# Ramanujan's tau function modulo 13 and 19

For a positive natural number `n`, there are two expressions for the residue of Ramanujan's
`τ(n + 1)`: modulo `13`, the sum of `(-1)^r τ_11(n - 13 P(r) + 1)` over integers `r` with
`13 P(r) ≤ n`; modulo `19`, the sum of `(-1)^r τ_5(n - 19 P(r) + 1)` over integers `r` with
`19 P(r) ≤ n`. Here `P(r) = r(3r - 1)/2` and `τ_k` is the generalized tau function.

For `ℓ = 13` and `ℓ = 19`, write `24 = (24 - ℓ) + ℓ`. Modulo the prime `ℓ`, the Frobenius map
turns the `ℓ`-th power of Euler's product `∏ (1 - q^m)` into `∏ (1 - q^(ℓ m))`, so
`∏ (1 - q^m)^24 ≡ ∏ (1 - q^m)^(24 - ℓ) ∏ (1 - q^(ℓ m))`, and Euler's pentagonal number theorem
expands the second factor. The coefficient of degree `s` in the first factor is
`τ_(24-ℓ)(s + 1)`, not `τ_(24-ℓ)(s)` as printed in the two statements.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Definition 1 (equation (2)), Theorem 10 (pp. 15–16, equation (22)),
  and Theorem 12 (pp. 16–17, equation (24)).
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)$ etc. in seriem simplicem*,
  Acta Academiae Scientiarum Imperialis Petropolitanae, vol. 1780, part I (1783), pp. 47–55,
  the pentagonal number theorem used in equation (1) of A39.
* The modulo 13 proof specializes the same coefficient lemmas as
  `ramanujanTau_succ_modEq_pentagonal_tau_five` in this module.
-/

namespace MetaMathlibExt

open PowerSeries

namespace ramanujanTau_succ_modEq_pentagonal_tau_five

/-- Multiplying a power series `A` by `∏ (1 - X^(p m)) = ∑_r (-1)^r X^(p P(r))`: the coefficient of
`X ^ n` is `∑ (-1)^r [X^(n - p P(r))] A` over the integers `r` with `p P(r) ≤ n`. -/
private theorem coeff_mul_expand_pentagonalSeries (A : ℤ⟦X⟧) (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    coeff n (A * expand p hp (pentagonalSeries ℤ)) =
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if p * pentagonal r ≤ n then (r.negOnePow : ℤ) * coeff (n - p * pentagonal r) A
        else 0 := by
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i _ * coeff j A)]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [coeff_expand_pentagonalSeries p hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Modulo a prime `ℓ`, the coefficients of `(∏ (1 - X^m)) ^ (k + ℓ)` and of
`(∏ (1 - X^m)) ^ k ∏ (1 - X^(ℓ m))` agree: the Frobenius map sends the `ℓ`-th power of Euler's
product to its expansion by `ℓ`. -/
private theorem coeff_pow_add_modEq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (k n : ℕ) :
    coeff n (pentagonalSeries ℤ ^ (k + ℓ)) ≡
      coeff n (pentagonalSeries ℤ ^ k * expand ℓ hℓ.out.ne_zero (pentagonalSeries ℤ)) [ZMOD ℓ] := by
  have key : map (Int.castRingHom (ZMod ℓ)) (pentagonalSeries ℤ ^ (k + ℓ)) =
      map (Int.castRingHom (ZMod ℓ))
        (pentagonalSeries ℤ ^ k * expand ℓ hℓ.out.ne_zero (pentagonalSeries ℤ)) := by
    rw [pow_add, map_mul, map_mul, map_expand, map_pow _ _ ℓ,
      ← map_frobenius_expand ℓ hℓ.out.ne_zero, ZMod.frobenius_zmod, map_id]
    rfl
  rw [← ZMod.intCast_eq_intCast_iff]
  change Int.castRingHom (ZMod ℓ) _ = Int.castRingHom (ZMod ℓ) _
  rw [← coeff_map, ← coeff_map, key]

/-- For a natural number `k`, `τ_k(m + 1)` is the coefficient of `X ^ m` in `(∏ (1 - X^j)) ^ k`. -/
private theorem generalizedTau_natCast_succ (k m : ℕ) :
    generalizedTau k (m + 1) = coeff m (pentagonalSeries ℤ ^ k) := by
  rw [generalizedTau_natCast, coeff_succ_X_mul]

end ramanujanTau_succ_modEq_pentagonal_tau_five

open ramanujanTau_succ_modEq_pentagonal_tau_five in
/-- **Ramanujan's $\tau$ modulo $19$ via $\tau_5$.** Let $\tau = \tau_{24}$ be Ramanujan's tau
function, where $\tau_k$ is the generalized tau function, and let $P(r) = r(3r - 1)/2$ for
integers $r$. For every integer $n \ge 1$,
$$\tau(n + 1) \equiv \sum_{19P(r) \le n} (-1)^r \tau_5(n - 19P(r) + 1) \pmod{19},$$
the sum running over all integers $r$ with $19P(r) \le n$.

The source record prints $\tau_5(s)$ in place of $\tau_5(s + 1)$, where $n = 19P(r) + s$;
that version is false at $n = 1$. The shifted index comes from the identity
$\prod_{m \ge 1} (1 - q^m)^5 (1 - q^{19m}) = \sum_{r, s} (-1)^r \tau_5(s + 1) q^{19P(r) + s}$,
which follows from Definition 1.1 and is used in the proof.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 12 (`integers-2024-A39-thm-12`). -/
public theorem ramanujanTau_succ_modEq_pentagonal_tau_five (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (n + 1) ≡
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if 19 * pentagonal r ≤ n then
          (r.negOnePow : ℤ) * generalizedTau 5 (n - 19 * pentagonal r + 1)
        else 0 [ZMOD 19] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [show (24 : ℤ) = ((5 + 19 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  refine (coeff_pow_add_modEq 19 5 (m + 1)).trans ?_
  rw [coeff_mul_expand_pentagonalSeries]
  simp_rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  rfl

open ramanujanTau_succ_modEq_pentagonal_tau_five in
/-- **Ramanujan's $\tau$ modulo $13$ via $\tau_{11}$.** Let $\tau = \tau_{24}$ be Ramanujan's tau
function, where $\tau_k$ is the generalized tau function, and let $P(r) = r(3r - 1)/2$ for
integers $r$. For every integer $n \ge 1$,
$$\tau(n + 1) \equiv \sum_{13P(r) \le n} (-1)^r \tau_{11}(n - 13P(r) + 1) \pmod{13},$$
the sum running over all integers $r$ with $13P(r) \le n$.

The source record prints $\tau_{11}(s)$ in place of $\tau_{11}(s + 1)$, where $n = 13P(r) + s$;
that version is false at $n = 1$. The shifted index comes from the identity
$\prod_{m \ge 1} (1 - q^m)^{11} (1 - q^{13m}) = \sum_{r, s} (-1)^r \tau_{11}(s + 1) q^{13P(r) + s}$,
which follows from Definition 1 and is used in the proof.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 10 (`integers-2024-A39-thm-10`). -/
public theorem ramanujanTau_succ_modEq_pentagonal_tau_eleven (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (n + 1) ≡
      ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if 13 * pentagonal r ≤ n then
          (r.negOnePow : ℤ) * generalizedTau 11 (n - 13 * pentagonal r + 1)
        else 0 [ZMOD 13] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [show (24 : ℤ) = ((11 + 13 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  refine (coeff_pow_add_modEq 13 11 (m + 1)).trans ?_
  rw [coeff_mul_expand_pentagonalSeries]
  simp_rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  rfl

end MetaMathlibExt
