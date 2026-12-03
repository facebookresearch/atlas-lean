/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

/-!
# Ramanujan's tau function modulo 11, 13 and 19

For a positive natural number `n`, these formulas express residues of Ramanujan's `τ(n + 1)`.
Modulo `13`, the residue is the sum of `(-1)^r τ_11(n - 13 P(r) + 1)` over integers `r` with
`13 P(r) ≤ n`; modulo `19`, it is the sum of `(-1)^r τ_5(n - 19 P(r) + 1)` over integers `r` with
`19 P(r) ≤ n`. Modulo `11`, it is the sum of `(-1)^(l+m+s+r)` over integer quadruples with
`P(l) + P(m) + 11 P(s) + 11 P(r) = n`. Here `P(r) = r(3r - 1)/2` and `τ_k` is the generalized
tau function.

For `ℓ = 13` and `ℓ = 19`, write `24 = (24 - ℓ) + ℓ`. Modulo the prime `ℓ`, the Frobenius map
turns the `ℓ`-th power of Euler's product `∏ (1 - q^m)` into `∏ (1 - q^(ℓ m))`, so
`∏ (1 - q^m)^24 ≡ ∏ (1 - q^m)^(24 - ℓ) ∏ (1 - q^(ℓ m))`, and Euler's pentagonal number theorem
expands the second factor. The coefficient of degree `s` in the first factor is
`τ_(24-ℓ)(s + 1)`, not `τ_(24-ℓ)(s)` as printed in the two statements.

For the modulo 11 congruence, the same Frobenius identity gives two dilated factors, since
`24 = 2 + 2 * 11`. Expanding all four factors gives the stated signed sum.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Definition 1 (equation (2)), Theorem 9 (pp. 14–15, equation (21)),
  Theorem 10 (pp. 15–16, equation (22)),
  and Theorem 12 (pp. 16–17, equation (24)).
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)$ etc. in seriem simplicem*,
  Acta Academiae Scientiarum Imperialis Petropolitanae, vol. 1780, part I (1783), pp. 47–55,
  the pentagonal number theorem used in equation (1) of A39.
* The modulo 13 proof specializes the same coefficient lemmas as
  `ramanujanTau_succ_modEq_pentagonal_tau_five` in this module. The modulo 11 proof reuses
  `coeff_mul_expand_pentagonalSeries` and the same Frobenius reduction.
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Convolution with a dilated pentagonal series.** For `n ≤ N` and `p ≠ 0`, multiplying
an integer power series `A` by `∏ (1 - X^(p m))` gives the coefficient of `X ^ n` as the
signed sum of the coefficients of degree `n - p P(r)` in `A` over `r ∈ [-N, N]` with
`p P(r) ≤ n`. -/
public theorem coeff_mul_expand_pentagonalSeries (A : ℤ⟦X⟧) (p : ℕ) (hp : p ≠ 0)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (A * expand p hp (pentagonalSeries ℤ)) =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        if p * pentagonal r ≤ n then (r.negOnePow : ℤ) * coeff (n - p * pentagonal r) A
        else 0 := by
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i _ * coeff j A)]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [coeff_expand_pentagonalSeries p hp ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn),
      Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem map_pentagonalSeries_pow_prime (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    map (Int.castRingHom (ZMod ℓ)) (pentagonalSeries ℤ ^ ℓ) =
      map (Int.castRingHom (ZMod ℓ)) (expand ℓ hℓ.out.ne_zero (pentagonalSeries ℤ)) := by
  rw [map_expand, map_pow, ← map_frobenius_expand ℓ hℓ.out.ne_zero, ZMod.frobenius_zmod, map_id]
  rfl

/-- Modulo a prime `ℓ`, the coefficients of `(∏ (1 - X^m)) ^ (k + ℓ)` and of
`(∏ (1 - X^m)) ^ k ∏ (1 - X^(ℓ m))` agree: the Frobenius map sends the `ℓ`-th power of Euler's
product to its expansion by `ℓ`. -/
private theorem coeff_pow_add_modEq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (k n : ℕ) :
    coeff n (pentagonalSeries ℤ ^ (k + ℓ)) ≡
      coeff n (pentagonalSeries ℤ ^ k * expand ℓ hℓ.out.ne_zero (pentagonalSeries ℤ)) [ZMOD ℓ] := by
  have key : map (Int.castRingHom (ZMod ℓ)) (pentagonalSeries ℤ ^ (k + ℓ)) =
      map (Int.castRingHom (ZMod ℓ))
        (pentagonalSeries ℤ ^ k * expand ℓ hℓ.out.ne_zero (pentagonalSeries ℤ)) := by
    rw [pow_add, map_mul, map_mul, map_pentagonalSeries_pow_prime ℓ]
  rw [← ZMod.intCast_eq_intCast_iff]
  change Int.castRingHom (ZMod ℓ) _ = Int.castRingHom (ZMod ℓ) _
  rw [← coeff_map, ← coeff_map, key]

/-- **Generalized tau at a successor index.** For a natural number `k`, `τ_k(m + 1)` is
the coefficient of `X ^ m` in `(∏ (1 - X^j)) ^ k`. -/
public theorem generalizedTau_natCast_succ (k m : ℕ) :
    generalizedTau k (m + 1) = coeff m (pentagonalSeries ℤ ^ k) := by
  rw [generalizedTau_natCast, coeff_succ_X_mul]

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
  rw [coeff_mul_expand_pentagonalSeries _ _ _ le_rfl]
  simp_rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  rfl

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
  rw [coeff_mul_expand_pentagonalSeries _ _ _ le_rfl]
  simp_rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  rfl

-- Pair two dilations while retaining a common interval for the pentagonal indices.
private theorem coeff_mul_expand_pentagonalSeries_pair (A : ℤ⟦X⟧) (p q : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0) {d N : ℕ} (hd : d ≤ N) :
    coeff d (A * expand q hq (pentagonalSeries ℤ) * expand p hp (pentagonalSeries ℤ)) =
      ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
        if p * pentagonal a + q * pentagonal b ≤ d then
          ((a + b).negOnePow : ℤ) * coeff (d - (p * pentagonal a + q * pentagonal b)) A
        else 0 := by
  rw [coeff_mul_expand_pentagonalSeries _ p hp hd]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p * pentagonal a ≤ d
  · rw [ite_eq_left ha, coeff_mul_expand_pentagonalSeries _ q hq ((Nat.sub_le ..).trans hd),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : q * pentagonal b ≤ d - p * pentagonal a
    · rw [ite_eq_left hb, ite_eq_left (by omega : p * pentagonal a + q * pentagonal b ≤ d),
        ← mul_assoc, Int.negOnePow_add, Units.val_mul, Nat.sub_sub]
    · rw [ite_eq_right hb, mul_zero, ite_eq_right (by omega)]
  · rw [ite_eq_right ha]
    symm
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega)

private theorem coeff_pentagonalSeries_fourfold_eleven (n : ℕ) :
    coeff n (expand 11 (by decide) (pentagonalSeries ℤ) *
        expand 11 (by decide) (pentagonalSeries ℤ) * pentagonalSeries ℤ * pentagonalSeries ℤ) =
      ∑ l ∈ Finset.Icc (-(n : ℤ)) n, ∑ m ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if pentagonal l + pentagonal m + 11 * pentagonal s + 11 * pentagonal r = n then
          ((l + m + s + r).negOnePow : ℤ)
        else 0 := by
  let E := pentagonalSeries ℤ
  let F := expand 11 (by decide) E
  change coeff n (F * F * E * E) = _
  have hpair (d : ℕ) (hd : d ≤ n) : coeff d (F * F) =
      ∑ s ∈ Finset.Icc (-(n : ℤ)) n, ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if 11 * pentagonal s + 11 * pentagonal r ≤ d then
          ((s + r).negOnePow : ℤ) *
            coeff (d - (11 * pentagonal s + 11 * pentagonal r)) (1 : ℤ⟦X⟧)
        else 0 := by
    simpa only [one_mul, E, F] using
      coeff_mul_expand_pentagonalSeries_pair 1 11 11 (by decide) (by decide) hd
  have houter := coeff_mul_expand_pentagonalSeries_pair (F * F) 1 1 one_ne_zero one_ne_zero
    (le_rfl : n ≤ n)
  simp only [expand_one_apply, one_mul] at houter
  rw [houter]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hlm : pentagonal l + pentagonal m ≤ n
  · rw [ite_eq_left hlm, hpair _ (Nat.sub_le ..), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrs : 11 * pentagonal s + 11 * pentagonal r ≤ n - (pentagonal l + pentagonal m)
    · rw [ite_eq_left hrs, coeff_one]
      by_cases h : pentagonal l + pentagonal m + 11 * pentagonal s + 11 * pentagonal r = n
      · rw [ite_eq_left h, ite_eq_left (by omega), mul_one, ← Units.val_mul, ← Int.negOnePow_add,
          ← add_assoc]
      · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero, mul_zero]
    · rw [ite_eq_right hrs, mul_zero, ite_eq_right (by omega)]
  · rw [ite_eq_right hlm]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    exact ite_eq_right (by omega)

/-- **Ramanujan's $\tau$ modulo $11$ via pentagonal numbers.** Let $\tau = \tau_{24}$ be Ramanujan's
tau function, where $\tau_k$ is the generalized tau function, and let $P(r) = r(3r - 1)/2$ for
integers $r$. For every integer $n \ge 1$, $\tau(n + 1)$ is congruent modulo $11$ to the sum of
$(-1)^{l + m + s + r}$ over all quadruples of integers $(l, m, s, r)$ with
$P(l) + P(m) + 11P(s) + 11P(r) = n$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 9 (`integers-2024-A39-thm-9`). -/
public theorem ramanujanTau_succ_modEq_pentagonal_sum_eleven (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (n + 1) ≡
      ∑ l ∈ Finset.Icc (-(n : ℤ)) n, ∑ m ∈ Finset.Icc (-(n : ℤ)) n, ∑ s ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
        if pentagonal l + pentagonal m + 11 * pentagonal s + 11 * pentagonal r = n then
          ((l + m + s + r).negOnePow : ℤ)
        else 0 [ZMOD 11] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hPrime : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let E := pentagonalSeries ℤ
  let F := expand 11 (by decide) E
  have hFrob : map (Int.castRingHom (ZMod 11)) (E ^ 24) =
      map (Int.castRingHom (ZMod 11)) (F * F * E * E) := by
    rw [show E ^ 24 = E ^ 11 * E ^ 11 * E * E by rw [← pow_add, ← pow_succ, ← pow_succ]]
    dsimp only [E, F]
    simp only [map_mul, map_pentagonalSeries_pow_prime 11]
  have hMod : coeff (m + 1) (E ^ 24) ≡ coeff (m + 1) (F * F * E * E) [ZMOD 11] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 11).mp
    change Int.castRingHom (ZMod 11) _ = Int.castRingHom (ZMod 11) _
    rw [← coeff_map, ← coeff_map, hFrob]
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast_succ]
  simpa only [E, F, coeff_pentagonalSeries_fourfold_eleven] using hMod

end MetaMathlibExt
