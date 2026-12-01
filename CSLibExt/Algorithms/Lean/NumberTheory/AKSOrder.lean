/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.NumberTheory.ModularOrder

import Mathlib.NumberTheory.Chebyshev

/-!
# A small modulus of large order for AKS

For a natural number $n \ge 2$, there is a positive modulus $r$, coprime to $n$, with
$r \le \max\{3, \lceil (\log_2 n)^5 \rceil\}$ and $\operatorname{ord}_r(n) > (\log_2 n)^2$.
For $n \ge 8$, the proof argues by contradiction with the least common multiple of the numbers
from $1$ to $\lceil (\log_2 n)^5 \rceil$. It treats prime powers whose prime divides $n$
separately from those coprime to $n$. For $2 \le n < 8$, it gives explicit witnesses.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemma 4.3 (p. 785), with Lemma 3.1 (p. 784) for the lcm bound.
  https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf
* M. Nair, "On Chebyshev-type inequalities for primes", *American Mathematical Monthly*
  **89** (1982), 126–129, cited by Agrawal, Kayal, and Saxena for the lcm bound.
-/

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.AKS

open Finset Real
open MathlibExt.NumberTheory.GaussPrimitiveRoots (mulOrdMod mulOrdMod_eq_orderOf_natCast)

private theorem logb_two_le_of_le_pow {n k : ℕ} (hn : 0 < n) (h : n ≤ 2 ^ k) :
    logb 2 (n : ℝ) ≤ k := by
  have h' : logb 2 (n : ℝ) ≤ logb 2 ((2 : ℝ) ^ k) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) (by exact_mod_cast h)
  rwa [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h'

private theorem le_logb_two_of_pow_le {n k : ℕ} (h : 2 ^ k ≤ n) :
    (k : ℝ) ≤ logb 2 (n : ℝ) := by
  have h' : logb 2 ((2 : ℝ) ^ k) ≤ logb 2 (n : ℝ) :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  rwa [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h'

private theorem sum_succ_mul_two (k : ℕ) :
    (∑ i ∈ range k, (i + 1)) * 2 = k * (k + 1) := by
  rw [← Nat.add_zero (∑ i ∈ range k, (i + 1)), ← sum_range_succ' (fun i : ℕ => i),
    sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

-- The exponent of the product is strictly less than the fourth power of the logarithm.
private theorem exponent_bound {L : ℝ} (hL : 3 ≤ L) {k t : ℕ}
    (hk : (k : ℝ) ≤ L ^ 2) (ht : (t : ℝ) ≤ 5 * L) :
    ((t + ∑ i ∈ range k, (i + 1) : ℕ) : ℝ) < L ^ 4 := by
  have hL₀ : 0 ≤ L := by linarith
  have hsum : ((∑ i ∈ range k, (i + 1) : ℕ) : ℝ) * 2 = (k : ℝ) * (k + 1) := by
    exact_mod_cast sum_succ_mul_two k
  have hprod : (k : ℝ) * (k + 1) ≤ L ^ 2 * (L ^ 2 + 1) := by
    gcongr
  have hlin : 5 * L ≤ 2 * L ^ 2 := by
    nlinarith [mul_nonneg hL₀ (show 0 ≤ 2 * L - 5 by linarith)]
  have hquad : 5 * L ^ 2 < L ^ 2 * L ^ 2 := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    calc
      (5 : ℝ) < 3 ^ 2 := by norm_num
      _ ≤ L ^ 2 := by gcongr
  rw [Nat.cast_add]
  nlinarith only [hsum, hprod, ht, hlin, hquad]

private theorem exists_modulus_of_logb_ge_three (n : ℕ) (hn : 2 ≤ n)
    (hL : 3 ≤ logb 2 (n : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ ⌈logb 2 (n : ℝ) ^ 5⌉₊ ∧ n.Coprime r ∧
      logb 2 (n : ℝ) ^ 2 < (mulOrdMod r n : ℝ) := by
  set L := logb 2 (n : ℝ) with hL_def
  set B := ⌈L ^ 5⌉₊
  set K := ⌊L ^ 2⌋₊
  set T := Nat.log 2 B
  set Q := ∏ i ∈ range K, (n ^ (i + 1) - 1)
  set P := n ^ T * Q
  have hn_pos : 0 < n := by omega
  have hL₀ : 0 ≤ L := by linarith
  have hB_ge : 7 ≤ B := by
    have h : (3 : ℝ) ^ 5 ≤ L ^ 5 := by gcongr
    have h' : (7 : ℝ) ≤ B := (by norm_num : (7 : ℝ) ≤ 3 ^ 5) |>.trans
      (h.trans (Nat.le_ceil _))
    exact_mod_cast h'
  have hB_pos : 0 < B := by omega
  have hpow (i : ℕ) : 1 < n ^ (i + 1) := one_lt_pow₀ (by omega) (by omega)
  have hP : 0 < P := mul_pos (pow_pos hn_pos _) <|
    Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (hpow i)
  by_contra! h
  -- Every maximal prime power in the lcm divides one of the two factors of `P`.
  have hlcm : Nat.lcmUpto B ∣ P := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero B) hP.ne').mp
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp, ← hp.pow_dvd_iff_le_factorization hP.ne']
    by_cases hpn : p ∣ n
    · exact dvd_mul_of_dvd_left
        ((Nat.pow_dvd_pow p (Nat.log_anti_left Nat.one_lt_two hp.two_le)).trans
          (pow_dvd_pow_of_dvd hpn T)) Q
    · let r := p ^ p.log B
      have hr : 0 < r := pow_pos hp.pos _
      have hcop : n.Coprime r := ((hp.coprime_iff_not_dvd.mpr hpn).symm).pow_right _
      have hd : mulOrdMod r n ≤ K := Nat.le_floor (h r hr (Nat.pow_log_le_self p hB_pos.ne') hcop)
      have : NeZero r := ⟨hr.ne'⟩
      have hd_pos : 0 < mulOrdMod r n := by
        rw [mulOrdMod_eq_orderOf_natCast hcop, ← ZMod.coe_unitOfCoprime n hcop, orderOf_units]
        exact orderOf_pos (ZMod.unitOfCoprime n hcop)
      have hcong : (1 : ℕ) ≡ n ^ mulOrdMod r n [MOD r] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_one, Nat.cast_pow, mulOrdMod_eq_orderOf_natCast hcop, pow_orderOf_eq_one]
      have hdvd := (Nat.modEq_iff_dvd' (one_le_pow₀ (by omega : 1 ≤ n))).mp hcong
      apply dvd_mul_of_dvd_right _ (n ^ T)
      have hi : mulOrdMod r n - 1 ∈ range K := mem_range.mpr (by omega)
      exact (by simpa only [Nat.sub_add_cancel hd_pos] using hdvd :
        r ∣ n ^ (mulOrdMod r n - 1 + 1) - 1).trans (dvd_prod_of_mem _ hi)
  have hB_le : B ≤ n ^ 5 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hL₀ (logb_two_le_of_le_pow hn_pos Nat.lt_two_pow_self.le) _
  have hT_le : (T : ℝ) ≤ 5 * L := by
    calc
      (T : ℝ) = (⌊logb 2 (B : ℝ)⌋₊ : ℝ) := by
        rw [show logb 2 (B : ℝ) = logb ((2 : ℕ) : ℝ) (B : ℝ) from rfl,
          Real.natFloor_logb_natCast]
      _ ≤ logb 2 (B : ℝ) := Nat.floor_le (logb_nonneg (by norm_num) (by exact_mod_cast hB_pos))
      _ ≤ logb 2 ((n : ℝ) ^ 5) :=
        logb_le_logb_of_le (by norm_num) (by exact_mod_cast hB_pos) (by exact_mod_cast hB_le)
      _ = 5 * L := by rw [hL_def, logb_pow]; norm_num
  let E := T + ∑ i ∈ range K, (i + 1)
  have hP_le : P ≤ n ^ E := by
    rw [pow_add, ← prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => Nat.sub_le ..)
  have hE : (E : ℝ) < L ^ 4 := exponent_bound hL (Nat.floor_le (sq_nonneg _)) hT_le
  have hlt : n ^ E < 2 ^ B := by
    suffices h' : logb 2 ((n : ℝ) ^ E) < logb 2 ((2 : ℝ) ^ B) by
      have := (logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (by positivity : 0 < (n : ℝ) ^ E) (by positivity : 0 < (2 : ℝ) ^ B)).mp h'
      exact_mod_cast this
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, ← hL_def]
    calc
      (E : ℝ) * L < L ^ 4 * L := mul_lt_mul_of_pos_right hE (by linarith)
      _ = L ^ 5 := by ring
      _ ≤ B := Nat.le_ceil _
  exact hlt.not_ge ((Chebyshev.two_pow_le_lcmUpto hB_ge).trans
    ((Nat.le_of_dvd hP hlcm).trans hP_le))

private theorem mulOrdMod_eq_of_small_powers {n r k : ℕ} (hc : n.Coprime r) (hk : 0 < k)
    (hpow : (n : ZMod r) ^ k = 1)
    (hsmall : ∀ m : Fin k, 0 < m.val → (n : ZMod r) ^ m.val ≠ 1) : mulOrdMod r n = k := by
  rw [mulOrdMod_eq_orderOf_natCast hc, orderOf_eq_iff hk]
  exact ⟨hpow, fun m hm hm₀ => hsmall ⟨m, hm⟩ hm₀⟩

private theorem modulus_le_ceil_of_le_pow {n r k : ℕ} (hk : 2 ^ k ≤ n) (hr : r ≤ k ^ 5) :
    r ≤ max 3 ⌈logb 2 (n : ℝ) ^ 5⌉₊ := by
  have h := le_logb_two_of_pow_le hk
  have h' : (k : ℝ) ^ 5 ≤ logb 2 (n : ℝ) ^ 5 := by gcongr
  have hb : (k : ℝ) ^ 5 ≤ (⌈logb 2 (n : ℝ) ^ 5⌉₊ : ℝ) := h'.trans (Nat.le_ceil _)
  exact le_max_of_le_right (hr.trans (by exact_mod_cast hb))

/-- **Existence of a small modulus of large order.** For every natural number `n ≥ 2`, there
is a positive natural number `r` coprime to `n` with $r \le \max\{3,\lceil (\log_2 n)^5\rceil\}$
and $\operatorname{ord}_r(n) > (\log_2 n)^2$. The logarithm is real and to base two; the ceiling
is taken after raising it to the fifth power.

Source: Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", Lemma 4.3 (p. 785). -/
theorem exists_small_modulus_large_order (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ max 3 ⌈logb 2 (n : ℝ) ^ 5⌉₊ ∧ n.Coprime r ∧
      logb 2 (n : ℝ) ^ 2 < (mulOrdMod r n : ℝ) := by
  by_cases h : 8 ≤ n
  · obtain ⟨r, hr, hrB, hc, ho⟩ := exists_modulus_of_logb_ge_three n hn
      (le_logb_two_of_pow_le (show 2 ^ 3 ≤ n from h))
    exact ⟨r, hr, le_max_of_le_right hrB, hc, ho⟩
  have hlog_nonneg : 0 ≤ logb 2 (n : ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le_three : logb 2 (n : ℝ) ≤ (3 : ℝ) :=
    logb_two_le_of_le_pow (by omega) (show n ≤ 2 ^ 3 by omega)
  have hsq : logb 2 (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ 2 := by gcongr
  interval_cases n
  · have ho : mulOrdMod 3 2 = 2 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨3, by decide, le_max_left .., by decide, ?_⟩
    norm_num [ho, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  · have ho : mulOrdMod 5 3 = 4 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    have hl : (3 : ℝ) / 2 ≤ logb 2 3 := by
      have h' : logb 2 ((2 : ℝ) ^ (3 : ℕ)) ≤ logb 2 ((3 : ℝ) ^ (2 : ℕ)) :=
        logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h'
      norm_num at h'
      linarith
    have hu : logb 2 (3 : ℝ) < 2 := by
      calc
        logb 2 (3 : ℝ) < logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
          logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
    refine ⟨5, by decide, le_max_of_le_right ?_, by decide, ?_⟩
    · have h' : ((3 : ℝ) / 2) ^ 5 ≤ logb 2 3 ^ 5 := by gcongr
      have hb : (5 : ℝ) ≤ (⌈logb 2 3 ^ 5⌉₊ : ℝ) :=
        (by norm_num : (5 : ℝ) ≤ ((3 : ℝ) / 2) ^ 5).trans (h'.trans (Nat.le_ceil _))
      exact_mod_cast hb
    · rw [ho]
      exact (pow_lt_pow_left₀ hu hlog_nonneg (by decide : (2 : ℕ) ≠ 0)).trans_le (by norm_num)
  · have ho : mulOrdMod 11 4 = 5 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨11, by decide, modulus_le_ceil_of_le_pow (k := 2) (by decide) (by decide),
      by decide, ?_⟩
    have hu : logb 2 (4 : ℝ) ≤ (2 : ℝ) :=
      logb_two_le_of_le_pow (n := 4) (k := 2) (by decide) (by decide)
    rw [ho]
    exact (pow_le_pow_left₀ hlog_nonneg hu 2).trans_lt (by norm_num)
  · have ho : mulOrdMod 17 5 = 16 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨17, by decide, modulus_le_ceil_of_le_pow (k := 2) (by decide) (by decide),
      by decide, ?_⟩
    rw [ho]
    exact hsq.trans_lt (by norm_num)
  · have ho : mulOrdMod 11 6 = 10 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨11, by decide, modulus_le_ceil_of_le_pow (k := 2) (by decide) (by decide),
      by decide, ?_⟩
    rw [ho]
    exact hsq.trans_lt (by norm_num)
  · have ho : mulOrdMod 11 7 = 10 := mulOrdMod_eq_of_small_powers (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨11, by decide, modulus_le_ceil_of_le_pow (k := 2) (by decide) (by decide),
      by decide, ?_⟩
    rw [ho]
    exact hsq.trans_lt (by norm_num)

end Cslib.Algorithms.Lean.AKS
