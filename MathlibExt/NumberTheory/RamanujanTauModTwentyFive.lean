/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.Interval
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

/-!
# Ramanujan's tau function modulo 25

For every positive natural number `n`, the residue of `τ(n + 1)` modulo 25 is a signed sum
of 5-regular partition counts, with offsets given by five times a triangular number plus
five times a generalized pentagonal number. The prime-power Euler product congruence reduces
the calculation to a product of the 5-regular partition series and the fourth power of the
Euler product with degrees dilated by five.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Theorem 14, pp. 18–19 (equation (27)).
* James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*, Journal of
  Integer Sequences 27 (2024), Article 24.4.7, Lemma 16 (the prime-power Euler product congruence).
* J. W. L. Glaisher, *A theorem in partitions*, The London, Edinburgh, and Dublin Philosophical
  Magazine and Journal of Science, Series 5, 16 (1883), pp. 546–551 (the partition identity used
  for the finite geometric factors).
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)(1-x^4)(1-x^5)(1-x^6)$
  etc. in seriem simplicem*, Acta Academiae Scientiarum Imperialis Petropolitanae, vol. 1780,
  part I (1783), pp. 47–55 (Euler's pentagonal number theorem).
* W. P. Reinhardt and P. L. Walker, *Theta Functions*, NIST Digital Library of Mathematical
  Functions, https://dlmf.nist.gov/20, equations (20.2.1) and (20.4.2) (Jacobi's cube identity).
  The formal series identities are `qEulerProduct_one`, `coeff_expand_pentagonalSeries`, and
  `pentagonalSeries_pow_three`.
* The proof of `qEulerProduct_five_eq_dilation` follows the private `euler_eq_expand` in
  `MathlibExt.Combinatorics.Enumerative.Partition.GeneralizedCubicPartition`. The finite geometric
  factors extend the argument of `qEulerProduct_one_mul_twoRegularSeries` in
  `MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions` from two to five.
-/

namespace MetaMathlibExt

open PowerSeries
open scoped PowerSeries.WithPiTopology

local notation "E" => pentagonalSeries ℤ
local notation "D" => expand 5 (by decide : (5 : ℕ) ≠ 0) (R := ℤ)
local notation "R₅" => lRegularPartitionSeries ℤ 5

private theorem qEulerProduct_five_eq_dilation : qEulerProduct 5 = D E := by
  have hcont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro j
    by_cases hj : 5 ∣ j
    · simpa [coeff_expand, hj] using (WithPiTopology.continuous_coeff ℤ (j / 5)).tendsto f
    · simp [coeff_expand, hj]
  have h := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map D hcont
  simpa [qEulerProduct, Function.comp_def, pow_mul] using h.tprod_eq

-- Glaisher's identity lets each part size contribute a finite geometric series.
private theorem fiveRegular_mul_pentagonal : R₅ * E = qEulerProduct 5 := by
  have hparts : HasProd (fun i : ℕ => ∑ j ∈ Finset.range 5, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) R₅ := by
    have hR : R₅ = mk (fun n => ((Nat.Partition.restricted n (¬ 5 ∣ ·)).card : ℤ)) := by
      ext n
      simp only [coeff_lRegularPartitionSeries, lRegularPartitionCount, Nat.Partition.restricted,
        coeff_mk]
    rw [hR]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 5)]
      using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 5) (by decide)
  have hprod := hparts.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)
  rw [qEulerProduct]
  refine (hprod.congr_fun fun i => ?_).tprod_eq.symm
  simpa only [pow_mul, Nat.mul_comm 5 (i + 1)] using
    (geom_sum_mul_neg ((X : ℤ⟦X⟧) ^ (i + 1)) 5).symm

-- Cancel the unit `E` only after mapping the integral identities into `ZMod 25`.
private theorem euler_pow_twentyfour_mod_twentyfive :
    map (Int.castRingHom (ZMod 25)) (E ^ 24) =
      map (Int.castRingHom (ZMod 25)) (R₅ * qEulerProduct 5 ^ 4) := by
  let φ := map (Int.castRingHom (ZMod 25))
  have hpow : φ (E ^ 25) = φ (qEulerProduct 5 ^ 5) := by
    ext n
    simp only [φ, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
    simpa [qEulerProduct_one] using qEulerProduct_pow_prime_pow_congruence 5 2 1 1
      Nat.prime_five (by decide) (by decide) (by decide) n
  change φ (E ^ 24) = φ (R₅ * qEulerProduct 5 ^ 4)
  refine (isUnit_pentagonalSeries_int.map φ).mul_right_cancel ?_
  rw [← map_mul, ← map_mul]
  calc
    φ (E ^ 24 * E) = φ (qEulerProduct 5 ^ 5) := hpow
    _ = φ ((R₅ * qEulerProduct 5 ^ 4) * E) := by
      rw [mul_right_comm, fiveRegular_mul_pentagonal, ← pow_succ']

-- Both expanded factors can be replaced by finite sums before taking the coefficient.
private theorem coeff_fiveRegular_mul_euler_four (n : ℕ) :
    coeff n (R₅ * qEulerProduct 5 ^ 4) =
      ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc (-(n : ℤ)) n,
        if 5 * (s * (s + 1) / 2) + 5 * pentagonal t ≤ n then
          (((s : ℤ) + t).negOnePow : ℤ) * ((2 * s + 1 : ℕ) : ℤ) *
            ((Nat.Partition.restricted (n - 5 * (s * (s + 1) / 2) - 5 * pentagonal t)
                (¬ 5 ∣ ·)).card : ℤ)
        else 0 := by
  let J : ℤ⟦X⟧ := ∑ s ∈ Finset.range (n + 1),
    monomial (5 * (s + 1).choose 2) ((-1 : ℤ) ^ s * (2 * (s : ℤ) + 1))
  let P : ℤ⟦X⟧ := ∑ t ∈ Finset.Icc (-(n : ℤ)) n,
    monomial (5 * pentagonal t) (t.negOnePow : ℤ)
  have hJ : trunc (n + 1) (D jacobiCubeSeries) = trunc (n + 1) J := by
    ext j
    simp only [coeff_trunc]
    split_ifs with hj
    · rw [coeff_expand]
      simp only [J, map_sum, coeff_monomial]
      by_cases hd : 5 ∣ j
      · obtain ⟨i, rfl⟩ := hd
        rw [ite_eq_left (dvd_mul_right 5 i), Nat.mul_div_cancel_left _ (by decide : 0 < 5),
          jacobiCubeSeries, coeff_mk]
        simp_rw [show ∀ s : ℕ, 5 * i = 5 * (s + 1).choose 2 ↔ (s + 1).choose 2 = i by
          intro s
          omega]
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro s _ hs
        rw [ite_eq_right]
        intro heq
        -- If a triangular number is `i`, its index is at most `i`.
        have ht := two_mul_choose_two_succ s
        rw [heq] at ht
        apply hs
        rw [Finset.mem_range]
        nlinarith
      · rw [ite_eq_right hd, Finset.sum_eq_zero]
        intro s _
        exact ite_eq_right (fun h => hd ⟨_, h⟩)
    · rfl
  -- `coeff_expand_pentagonalSeries` supplies the bound `|t| ≤ n` for contributing terms.
  have hP : trunc (n + 1) (D E) = trunc (n + 1) P := by
    ext j
    simp only [coeff_trunc]
    split_ifs with hj
    · rw [coeff_expand_pentagonalSeries 5 (by decide) (Nat.lt_succ_iff.mp hj)]
      simp only [P, map_sum, coeff_monomial, eq_comm (a := j)]
    · rfl
  have htrunc : trunc (n + 1) (D jacobiCubeSeries * D E) = trunc (n + 1) (J * P) := by
    rw [← trunc_trunc_mul_trunc, hJ, hP, trunc_trunc_mul_trunc]
  have hfour : qEulerProduct 5 ^ 4 = D jacobiCubeSeries * D E := by
    rw [qEulerProduct_five_eq_dilation, ← map_pow, show (4 : ℕ) = 3 + 1 by decide,
      pow_succ, map_mul, pentagonalSeries_pow_three]
  rw [hfour, mul_comm R₅]
  calc
    _ = coeff n ((J * P) * R₅) := by
      have h := congrArg (fun f : Polynomial ℤ => f.coeff n)
        (show trunc (n + 1) ((D jacobiCubeSeries * D E) * R₅) = trunc (n + 1) ((J * P) * R₅) by
          rw [← trunc_trunc_mul, htrunc, trunc_trunc_mul])
      simpa only [coeff_trunc, ite_eq_left (Nat.lt_succ_self n)] using h
    _ = _ := by
      simp only [J, P, Finset.sum_mul, Finset.mul_sum, map_sum, monomial_mul_monomial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (s + 1) s]
      rw [show ∀ (d : ℕ) (a : ℤ), monomial d a = C a * X ^ d by
        intro d a
        rw [X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]]
      simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero,
        Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      split_ifs
      · rw [coeff_lRegularPartitionSeries, ← Nat.sub_sub]
        simp only [lRegularPartitionCount, Nat.Partition.restricted]
        ring
      · rfl

/-- **Ramanujan's $\tau$ modulo $25$ via $5$-regular partitions.** Let $\tau = \tau_{24}$ be
Ramanujan's tau function, where $\tau_k$ is the generalized tau function. Let $R_5(m)$ be the
number of partitions of $m$ with no part divisible by $5$, and let $P(t) = t(3t - 1)/2$ for
integers $t$. For every integer $n \ge 1$,
$$\tau(n + 1) \equiv \sum (-1)^{s + t} (2s + 1) R_5\big(n - 5s(s + 1)/2 - 5P(t)\big) \pmod{25},$$
the sum running over all integers $s \ge 0$ and $t$ with $5s(s + 1)/2 + 5P(t) \le n$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 14 (`integers-2024-A39-thm-14`). -/
public theorem ramanujanTau_succ_modEq_five_regular_sum_twentyfive (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (n + 1) ≡
      ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc (-(n : ℤ)) n,
        if 5 * (s * (s + 1) / 2) + 5 * pentagonal t ≤ n then
          (((s : ℤ) + t).negOnePow : ℤ) * ((2 * s + 1 : ℕ) : ℤ) *
            ((Nat.Partition.restricted (n - 5 * (s * (s + 1) / 2) - 5 * pentagonal t)
                (¬ 5 ∣ ·)).card : ℤ)
        else 0 [ZMOD 25] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast, coeff_succ_X_mul,
    ← coeff_fiveRegular_mul_euler_four]
  apply (ZMod.intCast_eq_intCast_iff _ _ 25).mp
  simpa only [coeff_map, Int.coe_castRingHom] using
    congrArg (coeff (m + 1)) euler_pow_twentyfour_mod_twentyfive

end MetaMathlibExt
