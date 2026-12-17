/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.AlternatingHyperharmonic
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree
import MathlibExt.NumberTheory.PowerLogSumAsymptotics

/-!
# Prime-weighted power sums of type I alternating hyperharmonic numbers

The prime number theorem and power-logarithm summation transfer the type I
alternating hyperharmonic asymptotics to unrestricted and prime-restricted sums.
The restricted harmonic sums retain integer logarithm exponents.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 11 (`jis-2024-24.4.1-thm-11`).
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset
open scoped Topology

private theorem log_div_log_equiv :
    (fun t : ℝ => Real.log (t / Real.log t)) ~[atTop] Real.log := by
  have h := IsEquivalent.refl.sub_isLittleO
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop)
  refine h.congr_left ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp only [Pi.sub_apply]
  exact (Real.log_div (by positivity) (Real.log_pos ht).ne').symm
private theorem prime_log_equiv :
    (fun n : ℕ => Real.log (Nat.primeCounting n : ℝ)) ~[atTop]
      fun n : ℕ => Real.log n := by
  have h := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have ht : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  exact (h.symm.log ht).symm.trans
    (log_div_log_equiv.comp_tendsto tendsto_natCast_atTop_atTop)
private theorem prime_equiv :
    (fun l : ℕ => (Nat.nth Nat.Prime (l - 1) : ℝ)) ~[atTop]
      fun l : ℕ => (l : ℝ) * Real.log l := by
  let p := fun l => Nat.nth Nat.Prime (l - 1)
  have hp : Tendsto p atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)
  have hc : (fun l : ℕ => (Nat.primeCounting (p l) : ℝ)) =ᶠ[atTop]
      fun l : ℕ => (l : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with l hl
    change (Nat.primeCounting (Nat.nth Nat.Prime (l - 1)) : ℝ) = l
    have hs : Nat.primeCounting' (Nat.nth Nat.Prime (l - 1) + 1) =
        Nat.primeCounting' (Nat.nth Nat.Prime (l - 1)) + 1 :=
      Nat.count_succ_eq_succ_count (Nat.prime_nth_prime (l - 1))
    rw [Nat.primeCounting_eq_primeCounting'_succ, hs,
      Nat.primeCounting'_nth_eq, Nat.sub_add_cancel hl]
  have h :=
    (MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto
      hp).congr_left hc
  have hlog : (fun l : ℕ => Real.log (p l : ℝ)) ~[atTop] fun l : ℕ => Real.log l :=
    (log_div_log_equiv.comp_tendsto (tendsto_natCast_atTop_atTop.comp hp)).symm.trans
      (h.symm.log tendsto_natCast_atTop_atTop)
  refine (h.symm.mul hlog).congr_left ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hp).eventually_gt_atTop (1 : ℝ)] with l hl
  simp only [Pi.mul_apply]
  exact div_mul_cancel₀ _ (Real.log_pos hl).ne'
private theorem prime_filter (x : ℕ) :
    (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x) =
      Icc 1 (Nat.primeCounting x) := by
  have hle : Nat.primeCounting x ≤ x := by
    change Nat.count Nat.Prime (x + 1) ≤ x
    rw [Nat.count_succ', ite_eq_right Nat.not_prime_zero, add_zero]
    exact Nat.count_le _
  change Nat.count Nat.Prime (x + 1) ≤ x at hle
  ext l
  simp only [mem_filter, mem_Icc]
  have h := Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime (a := l - 1) (b := x + 1)
  change (1 ≤ l ∧ l ≤ x) ∧ Nat.nth Nat.Prime (l - 1) ≤ x ↔
    1 ≤ l ∧ l ≤ Nat.count Nat.Prime (x + 1)
  change l - 1 < Nat.count Nat.Prime (x + 1) ↔ Nat.nth Nat.Prime (l - 1) < x + 1 at h
  omega
private theorem power_log_sum {u : ℕ → ℝ} (a b : ℕ) {C : ℝ} (hC : 0 < C)
    (hu : u ~[atTop] fun l : ℕ => C * ((l : ℝ) ^ a * Real.log l ^ b)) :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, u l) ~[atTop]
      fun x : ℕ => C * ((x : ℝ) ^ (a + 1) * Real.log x ^ b / (a + 1)) := by
  have hs :=
    (MathlibExt.NumberTheory.PowerLogSumAsymptotics.sum_pow_mul_log_pow_isEquivalent a b 0).1
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ (a + 1) * Real.log x ^ b / (a + 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_pow_atTop (by omega : a + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by positivity : (0 : ℝ) < a + 1))
    filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with x hx
    simp only [Function.comp_apply] at hx ⊢
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) (by positivity)
  have hd := hs.symm.tendsto_atTop ht
  have hr (f : ℕ → ℝ) (x : ℕ) : ∑ l ∈ Icc 1 x, f l = ∑ l ∈ range x, f (l + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [Nat.add_comm 1]
  have he := hu.isLittleO.of_const_mul_right
  have he' := he.comp_tendsto (tendsto_add_atTop_nat 1)
  have hd' : Tendsto (fun x : ℕ => ∑ l ∈ range x,
      ((l + 1 : ℕ) : ℝ) ^ a * Real.log (l + 1 : ℕ) ^ b) atTop atTop := by
    simpa only [hr] using hd
  have hz : 0 ≤ fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ a * Real.log (l + 1 : ℕ) ^ b := by
    intro l
    have : 0 ≤ Real.log (l + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 l)
    positivity
  have hsum := (he'.sum_range hz hd').const_mul_right hC.ne'
  have hsum' : (fun x : ℕ => ∑ l ∈ Icc 1 x, u l) ~[atTop]
      fun x : ℕ => C * ∑ l ∈ Icc 1 x, (l : ℝ) ^ a * Real.log l ^ b := by
    change (fun x => (∑ l ∈ Icc 1 x, u l) -
      C * ∑ l ∈ Icc 1 x, (l : ℝ) ^ a * Real.log l ^ b) =o[atTop]
      (fun x => C * ∑ l ∈ Icc 1 x, (l : ℝ) ^ a * Real.log l ^ b)
    simpa only [Function.comp_apply, hr, Pi.sub_apply, sum_sub_distrib, ← mul_sum] using hsum
  exact hsum'.trans ((IsEquivalent.refl (u := fun _ : ℕ => C)).mul hs)
private theorem weighted_prime_sum {α m e d : ℕ} {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : f ~[atTop] fun l : ℕ => c * (l : ℝ) ^ e * Real.log l ^ d) :
    ((fun x : ℕ => ∑ l ∈ Icc 1 x, (Nat.nth Nat.Prime (l - 1) : ℝ) ^ α * f l ^ m)
      ~[atTop] fun x : ℕ => c ^ m * (x : ℝ) ^ (α + m * e + 1) *
        Real.log x ^ (α + m * d) / ((α + m * e + 1 : ℕ) : ℝ)) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
        (Nat.nth Nat.Prime (l - 1) : ℝ) ^ α * f l ^ m)
      ~[atTop] fun x : ℕ => c ^ m * (x : ℝ) ^ (α + m * e + 1) * Real.log x ^ (m * d) /
        (((α + m * e + 1 : ℕ) : ℝ) * Real.log x ^ (m * e + 1))) := by
  have hterm : (fun l : ℕ => (Nat.nth Nat.Prime (l - 1) : ℝ) ^ α * f l ^ m) ~[atTop]
      fun l : ℕ => c ^ m * ((l : ℝ) ^ (α + m * e) * Real.log l ^ (α + m * d)) := by
    refine ((prime_equiv.pow α).mul (hf.pow m)).congr_right ?_
    filter_upwards with l
    simp only [Pi.mul_apply, Pi.pow_apply, mul_pow, pow_add, pow_mul]
    ring
  have hS := power_log_sum (α + m * e) (α + m * d) (pow_pos hc m) hterm
  have hS' : (fun x : ℕ => ∑ l ∈ Icc 1 x, (Nat.nth Nat.Prime (l - 1) : ℝ) ^ α * f l ^ m)
      ~[atTop] fun x : ℕ => c ^ m * (x : ℝ) ^ (α + m * e + 1) *
        Real.log x ^ (α + m * d) / ((α + m * e + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_div_assoc, mul_assoc] using hS
  refine ⟨hS', ?_⟩
  simp_rw [prime_filter]
  have hcomp := hS'.comp_tendsto Nat.tendsto_primeCounting
  have hN := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have hG := (((IsEquivalent.refl (u := fun _ : ℕ => c ^ m)).mul
    (hN.pow (α + m * e + 1))).mul (prime_log_equiv.pow (α + m * d))).div
      (IsEquivalent.refl (u := fun _ : ℕ => ((α + m * e + 1 : ℕ) : ℝ)))
  refine (hcomp.trans (hG.congr_left ?_)).congr_right ?_
  · filter_upwards with x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (0 : ℝ)]
      with x hx
    simp only [Function.comp_apply] at hx
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, div_pow]
    have hA : ((α + m * e + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hx.ne', hA]
    simp only [pow_add, pow_mul, pow_one]
    ring
private theorem scaled_power_log {a : ℝ} (ha : 0 < a) {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) ~[atTop] fun n : ℕ => a * (n : ℝ)) (e : ℕ) :
    (fun n : ℕ => (t n : ℝ) ^ e * Real.log (t n)) ~[atTop]
      fun n : ℕ => a ^ e * (n : ℝ) ^ e * Real.log n := by
  have hc : (fun n : ℕ => Real.log (a * (n : ℝ))) ~[atTop] fun n : ℕ => Real.log n := by
    refine (IsEquivalent.refl.add_isLittleO
      ((Real.isLittleO_const_log_atTop (c := Real.log a)).comp_tendsto
        tendsto_natCast_atTop_atTop)).congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.add_apply, Function.comp_apply]
    rw [Real.log_mul ha.ne' hn0]
    ring
  have hl := (ht.log (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).trans hc
  refine ((ht.pow e).mul hl).congr_right ?_
  filter_upwards with n
  simp only [Pi.mul_apply, Pi.pow_apply, mul_pow, mul_assoc]
private theorem signed_harmonic_equiv {y : ℕ}
    (hb : (fun n : ℕ => signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) n)
      ~[atTop] fun n : ℕ => (n : ℝ) ^ (y - 1) * (-1) ^ (n - 1) * Real.log n /
        ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) :
    (fun n : ℕ => (-1 : ℝ) ^ (n - 1) *
      signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) n) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (y - 1) * Real.log n /
        ((2 ^ y * (y - 1).factorial : ℕ) : ℝ) := by
  have hn := (IsEquivalent.refl (u := fun n : ℕ => (-1 : ℝ) ^ (n - 1))).mul hb
  have hn' : (fun n : ℕ => (-1 : ℝ) ^ (n - 1) *
      signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) n) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (y - 1) * Real.log n /
        ((2 ^ y * (y - 1).factorial : ℕ) : ℝ) := by
    refine hn.congr_right ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
          ((n : ℝ) ^ (y - 1) * Real.log n / ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) := by ring
      _ = _ := by rw [hsign, one_mul]
  exact hn'
private theorem harmonic_subsequence {y : ℕ} (hy : 1 ≤ y)
    (hb : (fun n : ℕ => signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) n)
      ~[atTop] fun n : ℕ => (n : ℝ) ^ (y - 1) * (-1) ^ (n - 1) * Real.log n /
        ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) {t : ℕ → ℕ}
    (ht : Tendsto t atTop atTop)
    (hc : (fun n : ℕ => (t n : ℝ)) ~[atTop] fun n : ℕ => 2 * (n : ℝ)) :
    (fun n : ℕ => (-1 : ℝ) ^ (t n - 1) *
      signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) (t n)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (y - 1) * Real.log n / ((2 * (y - 1).factorial : ℕ) : ℝ) := by
  have hn' := signed_harmonic_equiv hb
  have hm := (scaled_power_log (by norm_num : (0 : ℝ) < 2) hc (y - 1)).div
    (IsEquivalent.refl (u := fun _ : ℕ => ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)))
  refine ((hn'.comp_tendsto ht).trans hm).congr_right ?_
  filter_upwards with n
  simp only [Pi.div_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : y = (y - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ y = 2 ^ (y - 1) * 2 := by
    calc
      (2 : ℝ) ^ y = 2 ^ ((y - 1) + 1) := congrArg (fun r : ℕ => (2 : ℝ) ^ r) he
      _ = _ := pow_succ _ _
  rw [hpow]
  field_simp

@[expose] public section

/-- **Prime-weighted power sums of type I alternating hyperharmonic numbers.** Let
$\alpha, m, y \ge 1$ and $q \ge 2$ be integers. Let $p_\ell$ be the $\ell$-th prime ($p_1 = 2$),
let $H_n^{(s,r,1)}$ be the signed iterated partial sum of order $r$, with alternating signs, of the
generalized harmonic numbers $H_n^{(s)} = \sum_{j=1}^{n} j^{-s}$, let
$\zeta(q) = \sum_{n \ge 1} n^{-q}$, and let $\bar\zeta$ be the alternating zeta function. For a
real sequence $f$ write
$$S_x(f) = \sum_{\ell=1}^{x} p_\ell^\alpha f(\ell)^m, \qquad
T_x(f) = \sum_{\substack{1 \le \ell \le x \\ p_\ell \le x}} p_\ell^\alpha f(\ell)^m,$$
put $E = my + 1$, $F = m(y-1) + 1$, $A = \alpha + E$ and $B = \alpha + F$, and let
$f_1(\ell) = H_\ell^{(1,2y+1,1)}$, $f_2(\ell) = H_\ell^{(q,2y+1,1)}$,
$f_3(\ell) = (-1)^{\ell-1} H_\ell^{(1,2y,1)}$, $f_4(\ell) = H_{2\ell-1}^{(1,2y,1)}$,
$f_5(\ell) = -H_{2\ell}^{(1,2y,1)}$, $f_6(\ell) = H_{2\ell-1}^{(q,2y,1)}$ and
$f_7(\ell) = -H_{2\ell}^{(q,2y,1)}$. Then, as the natural number $x$ tends to infinity,
$$S_x(f_1) \sim \frac{x^A (\log x)^{\alpha+m}}{(2^y y!)^m A}, \qquad
T_x(f_1) \sim \frac{x^A}{(2^y y!)^m A (\log x)^{m(y-1)+1}},$$
$$S_x(f_2) \sim \frac{\zeta(q)^m x^A (\log x)^\alpha}{(2^y y!)^m A}, \qquad
T_x(f_2) \sim \frac{\zeta(q)^m x^A}{(2^y y!)^m A (\log x)^E},$$
$$S_x(f_3) \sim \frac{x^B (\log x)^{\alpha+m}}{(2^y (y-1)!)^m B}, \qquad
T_x(f_3) \sim \frac{x^B}{(2^y (y-1)!)^m B (\log x)^{m(y-2)+1}},$$
for $i = 4, 5$
$$S_x(f_i) \sim \frac{x^B (\log x)^{\alpha+m}}{(2 (y-1)!)^m B}, \qquad
T_x(f_i) \sim \frac{x^B}{(2 (y-1)!)^m B (\log x)^{m(y-2)+1}},$$
and
$$S_x(f_6) \sim \frac{(\zeta(q) + \bar\zeta(q))^m x^B (\log x)^\alpha}{(2 (y-1)!)^m B}, \qquad
T_x(f_6) \sim \frac{(\zeta(q) + \bar\zeta(q))^m x^B}{(2 (y-1)!)^m B (\log x)^F},$$
$$S_x(f_7) \sim \frac{(\zeta(q) - \bar\zeta(q))^m x^B (\log x)^\alpha}{(2 (y-1)!)^m B}, \qquad
T_x(f_7) \sim \frac{(\zeta(q) - \bar\zeta(q))^m x^B}{(2 (y-1)!)^m B (\log x)^F}.$$

The exponent $m(y-2)+1$ of $\log x$ may be negative; the power is then an integer power.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 11 (`jis-2024-24.4.1-thm-11`). -/
public theorem sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    {α m q y : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hy : 1 ≤ y) (hq : 2 ≤ q) :
    let pr : ℕ → ℕ := fun l => Nat.nth Nat.Prime (l - 1)
    let ζq : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ q
    let HI := fun (s : ℝ) (r n : ℕ) => signedIteratedPartialSum true (generalizedHarmonic s) r n
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HI 1 (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ (α + m) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HI 1 (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * y + 1) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (y - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HI q (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => ζq ^ m * (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ (α) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HI q (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => ζq ^ m * (x : ℝ) ^ (α + m * y + 1) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((α + m * y + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * y + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * ((-1 : ℝ) ^ (l - 1) * HI 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α + m) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * ((-1 : ℝ) ^ (l - 1) * HI 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HI 1 (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α + m) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (-HI 1 (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α + m) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HI 1 (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (-HI 1 (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HI q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (ζq + alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HI q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (ζq + alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (y - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (-HI q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (ζq - alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (-HI q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (ζq - alternatingZeta q) ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((α + m * (y - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (y - 1) + 1)))
    := by
  dsimp only
  let Z : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ q
  let D : ℝ := ((2 ^ y * y.factorial : ℕ) : ℝ)
  let E : ℝ := ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)
  let F : ℝ := ((2 * (y - 1).factorial : ℕ) : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hZ : 0 < Z :=
    (Real.summable_one_div_nat_pow.mpr hq).tsum_pos (fun n => by positivity) 1 (by simp)
  have ha : alternatingZeta q = (1 - 2 / (2 : ℝ) ^ q) * Z := by
    simp only [alternatingZeta, ite_eq_right (by omega : q ≠ 1)]
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  have hp : (2 : ℝ) ≤ 2 ^ q := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq
    norm_num at this
    linarith
  have hzplus : 0 < Z + alternatingZeta q := by
    rw [ha]
    have hh : 0 < 2 / (2 : ℝ) ^ q := by positivity
    have hh' : 2 / (2 : ℝ) ^ q ≤ 1 := (div_le_one (by positivity)).2 hp
    nlinarith
  have hzminus : 0 < Z - alternatingZeta q := by
    rw [ha]
    have hh : 0 < (2 / (2 : ℝ) ^ q) * Z := mul_pos (by positivity) hZ
    nlinarith
  obtain ⟨b₁, b₂, b₃, b₇, b₆⟩ := alternatingHyperharmonic_typeI_isEquivalent hy hq
  have hf₁ : (fun l : ℕ => signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y + 1) l)
      ~[atTop] fun l : ℕ => (1 / D) * (l : ℝ) ^ y * Real.log l ^ 1 := by
    refine b₁.congr_right ?_
    filter_upwards with l
    simp only [pow_one, D]
    ring
  have hf₂ : (fun l : ℕ => signedIteratedPartialSum true (generalizedHarmonic q) (2 * y + 1) l)
      ~[atTop] fun l : ℕ => (Z / D) * (l : ℝ) ^ y * Real.log l ^ 0 := by
    refine b₂.congr_right ?_
    filter_upwards with l
    simp only [pow_zero, mul_one, Z, D]
    ring
  have hf₃ : (fun l : ℕ => (-1 : ℝ) ^ (l - 1) *
      signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) l)
      ~[atTop] fun l : ℕ => (1 / E) * (l : ℝ) ^ (y - 1) * Real.log l ^ 1 := by
    refine (signed_harmonic_equiv b₃).congr_right ?_
    filter_upwards with l
    simp only [pow_one, E]
    ring
  have hto : Tendsto (fun l : ℕ => 2 * l - 1) atTop atTop :=
    tendsto_atTop_mono (fun l : ℕ => (by omega : l ≤ 2 * l - 1)) tendsto_id
  have hte : Tendsto (fun l : ℕ => 2 * l) atTop atTop :=
    tendsto_atTop_mono (fun l : ℕ => (by omega : l ≤ 2 * l)) tendsto_id
  have hco : (fun l : ℕ => ((2 * l - 1 : ℕ) : ℝ)) ~[atTop] fun l : ℕ => 2 * (l : ℝ) := by
    refine (IsEquivalent.refl.sub_isLittleO
      ((isLittleO_const_left (c := (1 : ℝ))).2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))))).congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    simp only [Pi.sub_apply]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hce : (fun l : ℕ => ((2 * l : ℕ) : ℝ)) ~[atTop] fun l : ℕ => 2 * (l : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (IsEquivalent.refl (u := fun l : ℕ => 2 * (l : ℝ)))
  have hf₄ :
      (fun l : ℕ => signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) (2 * l - 1))
      ~[atTop] fun l : ℕ => (1 / F) * (l : ℝ) ^ (y - 1) * Real.log l ^ 1 := by
    refine ((harmonic_subsequence hy b₃ hto hco).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have he : 2 * l - 1 - 1 = 2 * (l - 1) := by omega
      simp only [he, pow_mul, neg_one_sq, one_pow, one_mul]
    · filter_upwards with l
      simp only [pow_one, F]
      ring
  have hf₅ : (fun l : ℕ => -signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) (2 * l))
      ~[atTop] fun l : ℕ => (1 / F) * (l : ℝ) ^ (y - 1) * Real.log l ^ 1 := by
    refine ((harmonic_subsequence hy b₃ hte hce).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have he : 2 * l - 1 = 2 * (l - 1) + 1 := by omega
      simp only [he, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
    · filter_upwards with l
      simp only [pow_one, F]
      ring
  have hf₆ :
      (fun l : ℕ => signedIteratedPartialSum true (generalizedHarmonic q) (2 * y) (2 * l - 1))
      ~[atTop] fun l : ℕ => ((Z + alternatingZeta q) / F) * (l : ℝ) ^ (y - 1) * Real.log l ^ 0 := by
    refine b₆.congr_right ?_
    filter_upwards with l
    simp only [pow_zero, mul_one, Z, F]
    ring
  have hf₇ : (fun l : ℕ => -signedIteratedPartialSum true (generalizedHarmonic q) (2 * y) (2 * l))
      ~[atTop] fun l : ℕ => ((Z - alternatingZeta q) / F) * (l : ℝ) ^ (y - 1) * Real.log l ^ 0 := by
    refine b₇.neg.congr_right ?_
    filter_upwards with l
    simp only [neg_neg, pow_zero, mul_one, Z, F]
    ring
  obtain ⟨h₁S, h₁T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos one_pos hD) hf₁
  obtain ⟨h₂S, h₂T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos hZ hD) hf₂
  obtain ⟨h₃S, h₃T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos one_pos hE) hf₃
  obtain ⟨h₄S, h₄T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos one_pos hF) hf₄
  obtain ⟨h₅S, h₅T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos one_pos hF) hf₅
  obtain ⟨h₆S, h₆T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos hzplus hF) hf₆
  obtain ⟨h₇S, h₇T⟩ := weighted_prime_sum (α := α) (m := m) (div_pos hzminus hF) hf₇
  refine ⟨h₁S.congr_right ?_, h₁T.congr_right ?_, h₂S.congr_right ?_, h₂T.congr_right ?_,
    h₃S.congr_right ?_, h₃T.congr_right ?_, h₄S.congr_right ?_, h₅S.congr_right ?_,
    h₄T.congr_right ?_, h₅T.congr_right ?_, h₆S.congr_right ?_, h₆T.congr_right ?_,
    h₇S.congr_right ?_, h₇T.congr_right ?_⟩
  all_goals
    filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (0 : ℝ)]
      with x hx
    simp only [Function.comp_apply] at hx
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one, div_pow, one_pow, D, E, F, Z]
    try
      rw [show (m : ℤ) * ((y : ℤ) - 2) + 1 =
        ((m * (y - 1) + 1 : ℕ) : ℤ) - (m : ℤ) by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hy, Nat.cast_one]
          ring, zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast]
    try
      rw [show m * y + 1 = (m * (y - 1) + 1) + m by
        have he : y = (y - 1) + 1 := by omega
        calc
          m * y + 1 = m * ((y - 1) + 1) + 1 := congrArg (fun r : ℕ => m * r + 1) he
          _ = _ := by ring]
    field_simp
  simp only [pow_add, pow_mul, pow_one]
  ring

end

end MetaMathlibExt
