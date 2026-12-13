/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Algebra.Order.Ring.GeomSum
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile

/-!
# Growth for the plane partition profile

The triangular cumulative profile specializes the canonical prime-harmonic growth law.
Bounds on the prime-power contributions compare summatory heights with the prime-harmonic
sum and give the two summatory growth laws.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 4.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Finset Asymptotics
open scoped Topology

private lemma plane_cumulative (k : ℕ) :
    (profilePartialSum (fun j => j) k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hsum : (∑ j ∈ Finset.Icc 1 k, j) = ∑ j ∈ Finset.range (k + 1), j := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    have h := Finset.sum_Ico_eq_sub (fun j : ℕ => (j : ℤ)) (by omega : 1 ≤ k + 1)
    have hh : (∑ j ∈ Finset.Ico 1 (k + 1), (j : ℤ)) =
        ∑ j ∈ Finset.range (k + 1), (j : ℤ) := by simpa using h
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hh
    exact_mod_cast hh
  have h := Finset.sum_range_id_mul_two (k + 1)
  rw [← hsum] at h
  have hh : (profilePartialSum (fun j => j) k : ℝ) * 2 = (k : ℝ) * ((k : ℝ) + 1) := by
    have : (profilePartialSum (fun j => j) k) * 2 = (k + 1) * k := by
      simpa [profilePartialSum] using h
    have hh : (profilePartialSum (fun j => j) k : ℝ) * 2 = ((k + 1 : ℕ) : ℝ) * k := by
      exact_mod_cast this
    push_cast at hh
    nlinarith only [hh]
  linarith
private lemma plane_cumulative_equivalent :
    (fun k : ℕ => (profilePartialSum (fun j => j) k : ℝ)) ~[atTop]
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ (2 : ℝ)) := by
  have hn : (fun k : ℕ => (k : ℝ) + 1) ~[atTop] (fun k : ℕ => (k : ℝ)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop (by
      simpa only [Function.comp_def, Real.norm_natCast] using
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := (IsEquivalent.refl (u := fun _ : ℕ => (1 / 2 : ℝ))).mul
    ((IsEquivalent.refl (u := fun k : ℕ => (k : ℝ))).mul hn)
  refine (h.congr_left (.of_forall fun k => ?_)).congr_right (.of_forall fun k => ?_)
  · simp only [Pi.mul_apply, plane_cumulative]
    ring
  · simp only [Pi.mul_apply, Real.rpow_two]
    ring

private noncomputable abbrev primeSum (H : ℕ → ℕ) (x : ℝ) :=
  ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (H p : ℝ) / p
private noncomputable abbrev heightSum (H : ℕ → ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (H n : ℝ)
private lemma summatory_bounds (H : ℕ → ℕ) (hH : IsCompletelyAdditiveNat H)
    (x : ℝ) (hx : 2 ≤ x) :
    x * primeSum H x ≤ 4 * heightSum H x ∧
      heightSum H x ≤ 2 * (x * primeSum H x) := by
  classical
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x ≤ 2 * (n : ℝ) := by
    have := Nat.lt_floor_add_one x
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [n] at *
    linarith
  have hterms (p : ℕ) (hp : p ∈ (Iic n).filter Nat.Prime) :
      x * ((H p : ℝ) / p) ≤
        4 * (H p : ℝ) * ∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), (n / p ^ a : ℕ) ∧
      (H p : ℝ) * (∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), (n / p ^ a : ℕ)) ≤
        2 * x * ((H p : ℝ) / p) := by
    obtain ⟨hpn, hprime⟩ := mem_filter.mp hp
    have hpn' : p ≤ n := mem_Iic.mp hpn
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    let s := ∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), (n / p ^ a : ℕ)
    have hfirst : n / p ≤ s := by
      simpa using (single_le_sum (fun a _ => Nat.zero_le (n / p ^ a))
        (show 1 ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n) from
          mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa⟩))
    have hcut : (Icc 1 n).filter (fun a => p ^ a ≤ n) = Ico 1 (Nat.log p n + 1) := by
      rw [Ico_add_one_right_eq_Icc]
      ext a
      simp only [mem_filter, mem_Icc,
        ← Nat.le_log_iff_pow_le hprime.one_lt (by omega : n ≠ 0)]
      have := Nat.log_le_self p n
      omega
    have hs : s ≤ n / (p - 1) := by
      dsimp [s]
      rw [hcut]
      exact Nat.geom_sum_Ico_le hprime.two_le _ _
    have hupper : p * s ≤ 2 * n := by
      have hpred : p ≤ 2 * (p - 1) := by have := hprime.two_le; omega
      calc
        p * s ≤ 2 * ((p - 1) * s) := by nlinarith [Nat.mul_le_mul_right s hpred]
        _ ≤ 2 * n := by
          exact Nat.mul_le_mul_left 2
            ((Nat.mul_le_mul_left (p - 1) hs).trans (Nat.mul_div_le n (p - 1)))
    have hlower : n ≤ 2 * (p * s) := by
      have hq : 1 ≤ n / p := Nat.div_pos hpn' hprime.pos
      have hlt := Nat.lt_mul_div_succ n hprime.pos
      nlinarith [Nat.mul_le_mul_left p hfirst,
        Nat.mul_le_mul_left p (show n / p + 1 ≤ 2 * (n / p) by omega)]
    have hupper' : (p : ℝ) * s ≤ 2 * x := by
      have h : (p : ℝ) * s ≤ 2 * (n : ℝ) := by exact_mod_cast hupper
      linarith
    have hlower' : x ≤ 4 * ((p : ℝ) * s) := by
      have h : (n : ℝ) ≤ 2 * ((p : ℝ) * s) := by exact_mod_cast hlower
      linarith
    constructor
    · rw [← mul_div_assoc, div_le_iff₀ hp']
      nlinarith only [mul_le_mul_of_nonneg_right hlower' (Nat.cast_nonneg (H p))]
    · rw [← mul_div_assoc, le_div_iff₀ hp']
      nlinarith only [mul_le_mul_of_nonneg_right hupper' (Nat.cast_nonneg (H p))]
  have hsum := sum_height_eq_sum_prime_powers hH hn
  have hsum' : heightSum H x =
      ∑ p ∈ (Iic n).filter Nat.Prime,
        (H p : ℝ) * ∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), (n / p ^ a : ℕ) := by
    rw [heightSum, ← Nat.cast_sum, hsum, Nat.cast_sum]
    apply sum_congr rfl
    intro p _
    rw [← mul_sum]
    push_cast
    rfl
  rw [hsum']
  constructor
  · rw [primeSum, mul_sum, mul_sum]
    exact sum_le_sum fun p hp => by simpa only [mul_assoc] using (hterms p hp).1
  · rw [primeSum, mul_sum, mul_sum]
    exact sum_le_sum fun p hp => by simpa only [mul_assoc] using (hterms p hp).2
private lemma summatory_theta (H : ℕ → ℕ) (hH : IsCompletelyAdditiveNat H) :
    heightSum H =Θ[atTop] (fun x : ℝ => x * primeSum H x) := by
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by exact sum_nonneg fun n _ => Nat.cast_nonneg _ : 0 ≤ heightSum H x),
      Real.norm_of_nonneg (by
        apply mul_nonneg (by linarith)
        exact sum_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) :
          0 ≤ x * primeSum H x)]
    exact (summatory_bounds H hH x hx).2
  · apply IsBigO.of_bound 4
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by exact sum_nonneg fun n _ => Nat.cast_nonneg _ : 0 ≤ heightSum H x),
      Real.norm_of_nonneg (by
        apply mul_nonneg (by linarith)
        exact sum_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) :
          0 ≤ x * primeSum H x)]
    exact (summatory_bounds H hH x hx).1

/-- **Growth for the plane partition profile.** Let $H_{\mathrm{seq}}$ be the canonical
sequential realization of the profile $\pi_k = k$ for $k \ge 1$, let
$S(x) = \sum_{p \le x} H_{\mathrm{seq}}(p)/p$ (the sum over primes $p \le x$) and
$F(x) = \sum_{1 \le n \le x} H_{\mathrm{seq}}(n)$, and let $m(x)$ be the number of primes
$p \le x$. Then, as $x \to \infty$ over the reals,
$S(x) \sim 2\sqrt{2}\, \sqrt{m(x)} / \log m(x)$,
$S(x) = \Theta\bigl(x^{1/2} / (\log x)^{3/2}\bigr)$, $F(x) = \Theta\bigl(x\, S(x)\bigr)$ and
$F(x) = \Theta\bigl(x^{3/2} / (\log x)^{3/2}\bigr)$, where $f = \Theta(g)$ means $f = O(g)$ and
$g = O(f)$.

Here the partial sums are $k(k+1)/2 \sim k^2/2$, so this is the case $\alpha = 2$, $C = 1/2$ of
the general growth laws.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 4 (`integers-2026-A116-cor-4`). -/
public theorem canonicalSeq_planePartitionProfile_growth :
    Asymptotics.IsEquivalent atTop
        (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
          (canonicalSeqHeight (fun k => k) p : ℝ) / p)
        (fun x : ℝ => 2 * Real.sqrt 2 *
          (Real.sqrt (Nat.primeCounting ⌊x⌋₊) / Real.log (Nat.primeCounting ⌊x⌋₊))) ∧
      (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
          (canonicalSeqHeight (fun k => k) p : ℝ) / p) =Θ[atTop]
        (fun x : ℝ => x ^ (1 / 2 : ℝ) / Real.log x ^ (3 / 2 : ℝ)) ∧
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (canonicalSeqHeight (fun k => k) n : ℝ)) =Θ[atTop]
        (fun x : ℝ => x * ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
          (canonicalSeqHeight (fun k => k) p : ℝ) / p) ∧
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (canonicalSeqHeight (fun k => k) n : ℝ)) =Θ[atTop]
        (fun x : ℝ => x ^ (3 / 2 : ℝ) / Real.log x ^ (3 / 2 : ℝ))
    := by
  obtain ⟨hprime, horder⟩ := canonicalSeq_primeHarmonicSum
    (π := fun k => k) (C := (1 / 2 : ℝ)) (α := 2)
    (by norm_num) (by norm_num) plane_cumulative_equivalent
  have hc : 2 / Real.sqrt (1 / 2) = 2 * Real.sqrt 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, div_inv_eq_mul]
  have horder' : primeSum (fun k => canonicalSeqHeight (fun j => j) k) =Θ[atTop]
      (fun x : ℝ => x ^ (1 / 2 : ℝ) / Real.log x ^ (3 / 2 : ℝ)) := by
    convert horder using 1; norm_num
  have htotal := summatory_theta (canonicalSeqHeight (fun k => k))
    (isCompletelyAdditiveNat_additiveOfPrimeValues _)
  refine ⟨?_, horder', htotal, ?_⟩
  · simpa only [← Real.sqrt_eq_rpow, hc] using hprime
  · refine htotal.trans ?_
    refine ((isTheta_refl (fun x : ℝ => x) atTop).mul horder').trans_isEquivalent ?_
    refine IsEquivalent.refl.congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_div_assoc, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]

end

end MetaMathlibExt
