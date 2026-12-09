/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.AlternatingHyperharmonic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree

/-!
# Type I alternating hyperharmonic power sums over squarefree numbers

The main theorem gives the fourteen weighted-sum asymptotics for Type I alternating
hyperharmonic numbers, with positive natural parameters `α`, `m`, `k`, `y` and `q ≥ 2`.
The proof transfers the public Type III weighted-sum asymptotics using equivalent sequences,
including sums restricted by the squarefree-number weight.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 12 (`jis-2024-24.4.1-thm-12`).
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset
open scoped Topology

/-
The proof of `sum_over_finsets` adapts `Asymptotics.IsLittleO.sum_range`, generalized
from `Finset.range n` to arbitrary finsets `s n`, with eventual nonnegativity.
Source: leanprover-community/mathlib4, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Analysis/Asymptotics/SpecificAsymptotics.lean.
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under the Apache 2.0 license. Author: Anatole Dedecker.
-/
private theorem sum_over_finsets {u v : ℕ → ℝ} (s : ℕ → Finset ℕ)
    (h : u ~[atTop] v) (hv : ∀ᶠ i in atTop, 0 ≤ v i)
    (hd : Tendsto (fun n => ∑ i ∈ s n, v i) atTop atTop) :
    (fun n => ∑ i ∈ s n, u i) ~[atTop] fun n => ∑ i ∈ s n, v i := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.isLittleO.bound he).and hv)
  let w : ℕ → ℝ := fun i => if i < N then ‖u i - v i‖ + ε / 2 * |v i| else 0
  let C := ∑ i ∈ range N, w i
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  have hb (i : ℕ) : ‖u i - v i‖ ≤ ε / 2 * v i + w i := by
    by_cases hi : i < N
    · simp only [w, ite_eq_left hi]
      have := neg_abs_le (v i)
      nlinarith
    · obtain ⟨hbound, hpos⟩ := hN i (Nat.le_of_not_gt hi)
      simpa [w, hi, Real.norm_eq_abs, abs_of_nonneg hpos] using hbound
  have hs (n : ℕ) : ∑ i ∈ s n, w i ≤ C := by
    calc
      ∑ i ∈ s n, w i = ∑ i ∈ (s n).filter (fun i => i < N), w i := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hn
        simp only [mem_filter, hi, true_and, not_lt] at hn
        simp [w, not_lt.mpr hn]
      _ ≤ ∑ i ∈ range N, w i := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact mem_range.mpr (mem_filter.mp hi).2
        · intro i _ _
          exact hw i
  filter_upwards [hd.eventually_ge_atTop (2 * C / ε), hd.eventually_ge_atTop 0] with n hn hn0
  change ‖(∑ i ∈ s n, u i) - ∑ i ∈ s n, v i‖ ≤ ε * ‖∑ i ∈ s n, v i‖
  rw [← sum_sub_distrib, Real.norm_of_nonneg hn0]
  have hC : C ≤ ε / 2 * ∑ i ∈ s n, v i := by
    have := (div_le_iff₀ hε).mp hn
    nlinarith
  calc
    ‖∑ i ∈ s n, (u i - v i)‖ ≤ ∑ i ∈ s n, ‖u i - v i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s n, (ε / 2 * v i + w i) := sum_le_sum fun i _ => hb i
    _ = ε / 2 * (∑ i ∈ s n, v i) + ∑ i ∈ s n, w i := by rw [sum_add_distrib, mul_sum]
    _ ≤ ε * ∑ i ∈ s n, v i := by linarith [hs n]

private theorem weighted_transfer (s : ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : ℕ) {f g M R : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hfg : f ~[atTop] fun n => C * g n) (hg : g ~[atTop] M)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hR : (fun n => ∑ i ∈ s n, w i * g i ^ m) ~[atTop] R)
    (hd : Tendsto R atTop atTop) :
    (fun n => ∑ i ∈ s n, w i * f i ^ m) ~[atTop] fun n => C ^ m * R n := by
  have ht : (fun i => w i * f i ^ m) ~[atTop] fun i => C ^ m * (w i * g i ^ m) := by
    have h := (IsEquivalent.refl (u := w) (l := atTop)).mul (hfg.pow m)
    refine h.congr_right (Eventually.of_forall fun i => ?_)
    dsimp
    rw [mul_pow]
    ring
  have hp : ∀ᶠ i in atTop, 0 ≤ C ^ m * (w i * g i ^ m) := by
    filter_upwards [hg.eventually_pos hM] with i hi
    exact mul_nonneg (pow_nonneg hC.le _) (mul_nonneg (hw i) (pow_nonneg hi.le _))
  have hd' : Tendsto (fun n => ∑ i ∈ s n, C ^ m * (w i * g i ^ m)) atTop atTop := by
    simpa only [mul_sum] using (hR.symm.tendsto_atTop hd).const_mul_atTop (pow_pos hC m)
  have h := sum_over_finsets s ht hp hd'
  have hr : (fun n => ∑ i ∈ s n, C ^ m * (w i * g i ^ m)) ~[atTop]
      fun n => C ^ m * R n := by
    have h := (IsEquivalent.refl (u := fun _ : ℕ => C ^ m) (l := atTop)).mul hR
    change (fun n => C ^ m * ∑ i ∈ s n, w i * g i ^ m) ~[atTop]
      (fun n => C ^ m * R n) at h
    simpa only [mul_sum] using h
  exact h.trans hr

private theorem model_tendsto (a b c d e : ℕ) (ha : 1 ≤ a) (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ a * Real.log n ^ b * Real.log (Real.log n) ^ c /
      (Real.log n ^ d * Real.log (Real.log n) ^ e)) atTop atTop := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hz : Tendsto (fun n : ℕ => Real.log n ^ (d + e) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n : ℕ in atTop, 0 < Real.log n ^ (d + e) / (n : ℝ) := by
    filter_upwards [hlog.eventually_gt_atTop 1, eventually_ge_atTop 1] with n hl hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hl0 : (0 : ℝ) < Real.log n := lt_trans zero_lt_one hl
    positivity
  have hi : Tendsto (fun n : ℕ => (n : ℝ) / Real.log n ^ (d + e)) atTop atTop := by
    simpa [Function.comp_def, inv_div] using
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩)
  have hlow := hi.const_mul_atTop hC
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hlog.eventually_ge_atTop 1, hloglog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hl hll hn
  dsimp only [Function.comp_def] at hl hll
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hna : (n : ℝ) ≤ (n : ℝ) ^ a := by
    simpa using pow_le_pow_right₀ hnR ha
  have hllL : Real.log (Real.log n) ≤ Real.log n :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log n)) (by linarith)
  have hden : Real.log n ^ d * Real.log (Real.log n) ^ e ≤ Real.log n ^ (d + e) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hllL e) (by positivity)
  have hnum : C * (n : ℝ) ≤ C * (n : ℝ) ^ a * Real.log n ^ b * Real.log (Real.log n) ^ c := by
    have h1 : 1 ≤ Real.log n ^ b := one_le_pow₀ hl
    have h2 : 1 ≤ Real.log (Real.log n) ^ c := one_le_pow₀ hll
    calc
      C * (n : ℝ) ≤ C * (n : ℝ) ^ a := mul_le_mul_of_nonneg_left hna hC.le
      _ ≤ C * (n : ℝ) ^ a * Real.log n ^ b := le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  change C * ((n : ℝ) / Real.log n ^ (d + e)) ≤ _
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

private theorem signed_even_model {y q : ℕ} (hy : 1 ≤ y) (hq : 2 ≤ q) :
    (fun n : ℕ => (-1 : ℝ) ^ (n - 1) *
      signedIteratedPartialSum true (generalizedHarmonic 1) (2 * y) n) ~[atTop]
    fun n : ℕ => (n : ℝ) ^ (y - 1) * Real.log n /
      ((2 ^ y * (y - 1).factorial : ℕ) : ℝ) := by
  have h := (alternatingHyperharmonic_typeI_isEquivalent hy hq).2.2.1
  refine ((IsEquivalent.refl (u := fun n : ℕ => (-1 : ℝ) ^ (n - 1)) (l := atTop)).mul h).congr_right
    (Eventually.of_forall fun n => ?_)
  have hs : (-1 : ℝ) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  dsimp
  linear_combination ((n : ℝ) ^ (y - 1) * Real.log n /
    ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) * hs

private theorem affine_model (y : ℕ) (t : ℕ → ℕ)
    (ht : (fun n : ℕ => (t n : ℝ)) ~[atTop] fun n : ℕ => 2 * (n : ℝ)) :
    (fun n : ℕ => (t n : ℝ) ^ (y - 1) * Real.log (t n)) ~[atTop]
    fun n : ℕ => (2 : ℝ) ^ (y - 1) * (n : ℝ) ^ (y - 1) * Real.log n := by
  have hlog : (fun n : ℕ => Real.log (t n)) ~[atTop] fun n : ℕ => Real.log n :=
    (ht.log (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).trans
      (by
        have h : (fun n : ℕ => Real.log n + Real.log 2) ~[atTop]
            fun n : ℕ => Real.log n :=
          (IsEquivalent.refl).add_const_of_norm_tendsto_atTop
            (tendsto_norm_atTop_atTop.comp
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
        refine h.congr_left ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.log_mul (by norm_num) (by positivity)]
        ring)
  have h := (ht.pow (y - 1)).mul hlog
  change (fun n : ℕ => (t n : ℝ) ^ (y - 1) * Real.log (t n)) ~[atTop]
    (fun n : ℕ => (2 * (n : ℝ)) ^ (y - 1) * Real.log n) at h
  simpa only [mul_pow, mul_assoc] using h

/-- **Type I alternating hyperharmonic power sums weighted by squarefree $k$-prime numbers.** Let
$\alpha, m, k, y \ge 1$ and $q \ge 2$ be integers. Let $p_{\ell,k}$ be the $\ell$-th squarefree
number with exactly $k$ prime factors, let $H_n^{(s,r,1)}$ be the signed iterated partial sum of
order $r$, with alternating signs, of the generalized harmonic numbers
$H_n^{(s)} = \sum_{j=1}^{n} j^{-s}$, let $\zeta(q) = \sum_{n \ge 1} n^{-q}$, and let $\bar\zeta$ be
the alternating zeta function. For a real sequence $f$ write
$$S_x(f) = \sum_{\ell=1}^{x} p_{\ell,k}^\alpha f(\ell)^m, \qquad
T_x(f) = \sum_{\substack{1 \le \ell \le x \\ p_{\ell,k} \le x}} p_{\ell,k}^\alpha f(\ell)^m,$$
put $K = (k-1)!$, $E = my + 1$, $F = m(y-1) + 1$, $A = \alpha + E$ and $B = \alpha + F$, and let
$f_1(\ell) = H_\ell^{(1,2y+1,1)}$, $f_2(\ell) = H_\ell^{(q,2y+1,1)}$,
$f_3(\ell) = (-1)^{\ell-1} H_\ell^{(1,2y,1)}$, $f_4(\ell) = H_{2\ell-1}^{(1,2y,1)}$,
$f_5(\ell) = -H_{2\ell}^{(1,2y,1)}$, $f_6(\ell) = H_{2\ell-1}^{(q,2y,1)}$ and
$f_7(\ell) = -H_{2\ell}^{(q,2y,1)}$. Then, as the natural number $x$ tends to infinity,
$$S_x(f_1) \sim \frac{K^\alpha x^A (\log x)^{\alpha+m}}{(2^y y!)^m A (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_1) \sim
\frac{x^A (\log \log x)^{E(k-1)}}{(2^y y!)^m K^E A (\log x)^{m(y-1)+1}},$$
$$S_x(f_2) \sim
\frac{K^\alpha \zeta(q)^m x^A (\log x)^\alpha}{(2^y y!)^m A (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_2) \sim
\frac{\zeta(q)^m x^A (\log \log x)^{E(k-1)}}{(2^y y!)^m K^E A (\log x)^E},$$
$$S_x(f_3) \sim
\frac{K^\alpha x^B (\log x)^{\alpha+m}}{(2^y (y-1)!)^m B (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_3) \sim
\frac{x^B (\log \log x)^{F(k-1)}}{(2^y (y-1)!)^m K^F B (\log x)^{m(y-2)+1}},$$
for $i = 4, 5$
$$S_x(f_i) \sim
\frac{K^\alpha x^B (\log x)^{\alpha+m}}{(2 (y-1)!)^m B (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_i) \sim
\frac{x^B (\log \log x)^{F(k-1)}}{(2 (y-1)!)^m K^F B (\log x)^{m(y-2)+1}},$$
and
$$S_x(f_6) \sim \frac{K^\alpha (\zeta(q) + \bar\zeta(q))^m x^B (\log x)^\alpha}
{(2 (y-1)!)^m B (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_6) \sim \frac{(\zeta(q) + \bar\zeta(q))^m x^B (\log \log x)^{F(k-1)}}
{(2 (y-1)!)^m K^F B (\log x)^F},$$
$$S_x(f_7) \sim \frac{K^\alpha (\zeta(q) - \bar\zeta(q))^m x^B (\log x)^\alpha}
{(2 (y-1)!)^m B (\log \log x)^{\alpha(k-1)}},
\qquad T_x(f_7) \sim \frac{(\zeta(q) - \bar\zeta(q))^m x^B (\log \log x)^{F(k-1)}}
{(2 (y-1)!)^m K^F B (\log x)^F}.$$

The exponent $m(y-2)+1$ of $\log x$ may be negative; the power is then an integer power.

The paper prints the second sum of its seventh item,
$\sum p_{\ell,k}^\alpha (-H_{2\ell}^{(1,2y,1)})^m$, over $p_{\ell,k} \le x$ but gives it the
asymptotic of a sum over $\ell \le x$, and the version over $p_{\ell,k} \le x$ is its eighth item;
it is read here as $S_x(f_5)$, a sum over $\ell \le x$, as in Theorem 11.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 12 (`jis-2024-24.4.1-thm-12`). -/
public theorem sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    {α m k q y : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hk : 1 ≤ k) (hy : 1 ≤ y) (hq : 2 ≤ q) :
    let pk : ℕ → ℕ := fun l =>
      Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = k) (l - 1)
    let ζq : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ q
    let HI := fun (s : ℝ) (r n : ℕ) => signedIteratedPartialSum true (generalizedHarmonic s) r n
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (HI 1 (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ (α + m) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m *
          ((α + m * y + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (HI 1 (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * y + 1) * Real.log (Real.log x) ^ ((m * y + 1) * (k - 1)) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * y + 1) *
          ((α + m * y + 1 : ℕ) : ℝ) * Real.log x ^ (m * (y - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (HI q (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * ζq ^ m *
        (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ (α) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m *
          ((α + m * y + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (HI q (2 * y + 1) l) ^ m) ~[atTop]
      fun x : ℕ => ζq ^ m * (x : ℝ) ^ (α + m * y + 1) *
        Real.log (Real.log x) ^ ((m * y + 1) * (k - 1)) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * y + 1) *
          ((α + m * y + 1 : ℕ) : ℝ) * Real.log x ^ (m * y + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * ((-1 : ℝ) ^ (l - 1) * HI 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α + m) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * ((-1 : ℝ) ^ (l - 1) * HI 1 (2 * y) l) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
        (((2 ^ y * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
            ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (HI 1 (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α + m) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (-HI 1 (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log x ^ (α + m) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (HI 1 (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (-HI 1 (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ ((m : ℤ) * ((y : ℤ) - 2) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (HI q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (ζq + alternatingZeta q) ^ m *
        (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (HI q (2 * y) (2 * l - 1)) ^ m) ~[atTop]
      fun x : ℕ => (ζq + alternatingZeta q) ^ m *
        (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ (m * (y - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (-HI q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * (ζq - alternatingZeta q) ^ m *
        (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ (α) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (-HI q (2 * y) (2 * l)) ^ m) ~[atTop]
      fun x : ℕ => (ζq - alternatingZeta q) ^ m *
        (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
        (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
          ((α + m * (y - 1) + 1 : ℕ) : ℝ) * Real.log x ^ (m * (y - 1) + 1)))
    := by
  intro pk ζq HI
  let HIII := fun (s : ℝ) (r n : ℕ) =>
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic s) r n
  have hI := alternatingHyperharmonic_typeI_isEquivalent hy hq
  have hIII := alternatingHyperharmonic_typeIII_isEquivalent (y := y) (p := q) hy (by omega)
  have hIIIh := alternatingHyperharmonic_typeIII_isEquivalent (y := y) (p := 1) hy le_rfl
  have hIIIh' := alternatingHyperharmonic_typeIII_isEquivalent (y := y + 1) (p := 1)
    (by omega) le_rfl
  have hSum := sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := α) (m := m) (k := k) (p := 1) (q := q) (y := y) hα hm hk le_rfl hy hq
  have hSum' := sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := α) (m := m) (k := k) (p := 1) (q := q) (y := y + 1) hα hm hk le_rfl (by omega) hq
  have hz : 0 < ζq := by
    exact (Real.summable_one_div_nat_pow.mpr hq).tsum_pos
      (fun i => by positivity) 1 (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : (fun n : ℕ => HI 1 (2 * y + 1) n) ~[atTop]
      fun n : ℕ => 2 * HIII 1 (2 * (y + 1)) n := by
    have h := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ)) (l := atTop)).mul hIIIh'.2.1
    refine hI.1.trans (h.congr_right (Eventually.of_forall fun n => ?_)).symm
    dsimp
    simp only [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h₂ : (fun n : ℕ => HI q (2 * y + 1) n) ~[atTop]
      fun n : ℕ => (ζq / Real.log 2) * HIII 1 (2 * y + 1) n := by
    have h := (IsEquivalent.refl (u := fun _ : ℕ => ζq / Real.log 2) (l := atTop)).mul hIIIh.1
    simp only [Nat.cast_one] at h
    have ht : (fun n : ℕ => (ζq / Real.log 2) * HIII 1 (2 * y + 1) n) ~[atTop]
        fun n : ℕ => (n : ℝ) ^ y * ζq / ((2 ^ y * y.factorial : ℕ) : ℝ) := by
      refine h.congr_right (Eventually.of_forall fun n => ?_)
      dsimp
      rw [alternatingZeta_one]
      field_simp [hlog2.ne']
    exact hI.2.1.trans ht.symm
  have h₃ : (fun n : ℕ => (-1 : ℝ) ^ (n - 1) * HI 1 (2 * y) n) ~[atTop]
      fun n : ℕ => (1 : ℝ) * HIII 1 (2 * y) n := by
    simpa only [one_mul] using (signed_even_model hy hq).trans hIIIh.2.1.symm
  have heven : (fun n : ℕ => ((2 * n : ℕ) : ℝ)) ~[atTop] fun n : ℕ => 2 * (n : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact IsEquivalent.refl
  have hodd : (fun n : ℕ => ((2 * n - 1 : ℕ) : ℝ)) ~[atTop] fun n : ℕ => 2 * (n : ℝ) := by
    have h0 := IsEquivalent.refl (u := fun n : ℕ => 2 * (n : ℝ)) (l := atTop)
    have h := h0.add_const_of_norm_tendsto_atTop
      (c := -1) (tendsto_norm_atTop_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine h.congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₄ : (fun n : ℕ => HI 1 (2 * y) (2 * n - 1)) ~[atTop]
      fun n : ℕ => (2 : ℝ) ^ (y - 1) * HIII 1 (2 * y) n := by
    have h := (signed_even_model hy hq).comp_tendsto
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n - 1)) tendsto_id)
    have hm := (affine_model y (fun n => 2 * n - 1) hodd).div
      (IsEquivalent.refl (u := fun _ : ℕ => ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) (l := atTop))
    have h' := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ) ^ (y - 1)) (l := atTop)).mul hIIIh.2.1
    refine ((h.congr_left ?_).trans hm).trans (h'.congr_right ?_).symm
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp [HI]
      have he : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
      rw [he, pow_mul]
      norm_num
    · filter_upwards with n
      dsimp
      ring
  have h₅ : (fun n : ℕ => -HI 1 (2 * y) (2 * n)) ~[atTop]
      fun n : ℕ => (2 : ℝ) ^ (y - 1) * HIII 1 (2 * y) n := by
    have h := (signed_even_model hy hq).comp_tendsto
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id)
    have hm := (affine_model y (fun n => 2 * n) heven).div
      (IsEquivalent.refl (u := fun _ : ℕ => ((2 ^ y * (y - 1).factorial : ℕ) : ℝ)) (l := atTop))
    have h' := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ) ^ (y - 1)) (l := atTop)).mul hIIIh.2.1
    refine ((h.congr_left ?_).trans hm).trans (h'.congr_right ?_).symm
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp [HI]
      have he : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      rw [he, pow_succ, pow_mul]
      norm_num
    · filter_upwards with n
      dsimp
      ring
  have h₆ : (fun n : ℕ => HI q (2 * y) (2 * n - 1)) ~[atTop]
      fun n : ℕ => (1 : ℝ) * HIII q (2 * y) (2 * n - 1) := by
    simpa only [one_mul] using hI.2.2.2.2.trans (hIII.2.2.2 hq).symm
  have h₇ : (fun n : ℕ => -HI q (2 * y) (2 * n)) ~[atTop]
      fun n : ℕ => (1 : ℝ) * HIII q (2 * y) (2 * n) := by
    have h : (fun n : ℕ => -HI q (2 * y) (2 * n)) ~[atTop]
        fun n : ℕ => (n : ℝ) ^ (y - 1) * (ζq - alternatingZeta q) /
          ((2 * (y - 1).factorial : ℕ) : ℝ) := by
      simpa only [neg_neg] using hI.2.2.2.1.neg
    simpa only [one_mul] using h.trans (hIII.2.2.1 hq).symm
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : q ≠ 1 := by omega
  have hpow : (2 : ℝ) ^ (1 - (q : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hzp : 0 < ζq + alternatingZeta q := by
    dsimp only [alternatingZeta]
    rw [ite_eq_right hq1]
    change 0 < ζq + (1 - (2 : ℝ) ^ (1 - (q : ℝ))) * ζq
    positivity
  have hzm : 0 < ζq - alternatingZeta q := by
    dsimp only [alternatingZeta]
    rw [ite_eq_right hq1]
    change 0 < ζq - (1 - (2 : ℝ) ^ (1 - (q : ℝ))) * ζq
    have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - (q : ℝ))
    nlinarith
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hMh (z : ℕ) : ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ (z - 1) * Real.log n /
        ((2 ^ z * (z - 1).factorial : ℕ) : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop 1] with n hl hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hMo : ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ y * alternatingZeta 1 / ((2 ^ y * y.factorial : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [alternatingZeta_one]
    positivity
  have hMz (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ (y - 1) * r / ((2 * (y - 1).factorial : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have growS (E b D : ℕ) (hD : 0 < D) (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * r ^ m *
        (x : ℝ) ^ (α + E) * Real.log x ^ b /
          ((D : ℝ) ^ m * (α + E : ℕ) * Real.log (Real.log x) ^ (α * (k - 1))))
        atTop atTop := by
    have hA : (0 : ℝ) < (α + E : ℕ) := by exact_mod_cast (by omega : 0 < α + E)
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h := model_tendsto (α + E) b 0 0 (α * (k - 1)) (by omega)
      (((k - 1).factorial : ℝ) ^ α * r ^ m / ((D : ℝ) ^ m * (α + E : ℕ))) (by positivity)
    refine h.congr (fun x => ?_)
    simp only [pow_zero, mul_one, one_mul]
    ring
  have growT (E c b d D : ℕ) (hD : 0 < D) (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℕ => r ^ m * (x : ℝ) ^ (α + E) * Real.log x ^ b *
        Real.log (Real.log x) ^ c /
          ((D : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ E * (α + E : ℕ) * Real.log x ^ d))
        atTop atTop := by
    have hA : (0 : ℝ) < (α + E : ℕ) := by exact_mod_cast (by omega : 0 < α + E)
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h := model_tendsto (α + E) b c d 0 (by omega)
      (r ^ m / ((D : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ E * (α + E : ℕ))) (by positivity)
    refine h.congr (fun x => ?_)
    simp only [pow_zero, mul_one]
    ring
  have harmS (z : ℕ) :
      Tendsto (fun x : ℕ => ((k - 1).factorial : ℝ) ^ α *
        (x : ℝ) ^ (α + m * (z - 1) + 1) * Real.log x ^ (α + m) /
          (((2 ^ z * (z - 1).factorial : ℕ) : ℝ) ^ m *
            (α + m * (z - 1) + 1 : ℕ) * Real.log (Real.log x) ^ (α * (k - 1))))
        atTop atTop := by
    simpa only [one_pow, mul_one, Nat.add_assoc] using
      growS (m * (z - 1) + 1) (α + m) (2 ^ z * (z - 1).factorial) (by positivity) 1 one_pos
  have harmT (z : ℕ) (hz : 1 ≤ z) :
      Tendsto (fun x : ℕ => (x : ℝ) ^ (α + m * (z - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (z - 1) + 1) * (k - 1)) /
          (((2 ^ z * (z - 1).factorial : ℕ) : ℝ) ^ m *
            ((k - 1).factorial : ℝ) ^ (m * (z - 1) + 1) *
            (α + m * (z - 1) + 1 : ℕ) * Real.log x ^ ((m : ℤ) * ((z : ℤ) - 2) + 1)))
        atTop atTop := by
    have h := growT (m * (z - 1) + 1) ((m * (z - 1) + 1) * (k - 1)) m
      (m * (z - 1) + 1) (2 ^ z * (z - 1).factorial) (by positivity) 1 one_pos
    refine h.congr' ?_
    filter_upwards [hlog] with x hx
    have he : (m : ℤ) * ((z : ℤ) - 2) + 1 = (m * (z - 1) + 1 : ℕ) - (m : ℤ) := by
      push_cast [Nat.cast_sub hz]
      ring
    rw [he, zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast]
    simp only [one_pow, one_mul, Nat.add_assoc, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hw (i : ℕ) : 0 ≤ (pk i : ℝ) ^ α := by positivity
  have transS {f g M R : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
      (hf : f ~[atTop] fun i => C * g i) (hg : g ~[atTop] M)
      (hM : ∀ᶠ i in atTop, 0 < M i)
      (hR : (fun x : ℕ => ∑ i ∈ Icc 1 x, (pk i : ℝ) ^ α * g i ^ m) ~[atTop] R)
      (hd : Tendsto R atTop atTop) :
      (fun x : ℕ => ∑ i ∈ Icc 1 x, (pk i : ℝ) ^ α * f i ^ m) ~[atTop]
        fun x => C ^ m * R x :=
    weighted_transfer (fun x => Icc 1 x) (fun i => (pk i : ℝ) ^ α) hw m hc hf hg hM hR hd
  have transT {f g M R : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
      (hf : f ~[atTop] fun i => C * g i) (hg : g ~[atTop] M)
      (hM : ∀ᶠ i in atTop, 0 < M i)
      (hR : (fun x : ℕ => ∑ i ∈ (Icc 1 x).filter (fun i => pk i ≤ x),
          (pk i : ℝ) ^ α * g i ^ m) ~[atTop] R)
      (hd : Tendsto R atTop atTop) :
      (fun x : ℕ => ∑ i ∈ (Icc 1 x).filter (fun i => pk i ≤ x),
          (pk i : ℝ) ^ α * f i ^ m) ~[atTop] fun x => C ^ m * R x :=
    weighted_transfer (fun x => (Icc 1 x).filter (fun i => pk i ≤ x))
      (fun i => (pk i : ℝ) ^ α) hw m hc hf hg hM hR hd
  have zetaS (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * r ^ m *
        (x : ℝ) ^ (α + m * (y - 1) + 1) * Real.log x ^ α /
          (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
            (α + m * (y - 1) + 1 : ℕ) * Real.log (Real.log x) ^ (α * (k - 1))))
        atTop atTop := by
    simpa only [Nat.add_assoc] using growS (m * (y - 1) + 1) α
      (2 * (y - 1).factorial) (by positivity) r hr
  have zetaT (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℕ => r ^ m * (x : ℝ) ^ (α + m * (y - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (y - 1) + 1) * (k - 1)) /
          (((2 * (y - 1).factorial : ℕ) : ℝ) ^ m *
            ((k - 1).factorial : ℝ) ^ (m * (y - 1) + 1) *
            (α + m * (y - 1) + 1 : ℕ) * Real.log x ^ (m * (y - 1) + 1)))
        atTop atTop := by
    simpa only [pow_zero, mul_one, Nat.add_assoc] using
      growT (m * (y - 1) + 1) ((m * (y - 1) + 1) * (k - 1)) 0 (m * (y - 1) + 1)
        (2 * (y - 1).factorial) (by positivity) r hr
  have hOddS : Tendsto (fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * alternatingZeta 1 ^ m *
      (x : ℝ) ^ (α + m * y + 1) * Real.log x ^ α /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m *
          (α + m * y + 1 : ℕ) * Real.log (Real.log x) ^ (α * (k - 1)))) atTop atTop := by
    simpa only [Nat.add_assoc, alternatingZeta_one] using growS (m * y + 1) α
      (2 ^ y * y.factorial) (by positivity) (Real.log 2) hlog2
  have hOddT : Tendsto (fun x : ℕ => alternatingZeta 1 ^ m *
      (x : ℝ) ^ (α + m * y + 1) * Real.log (Real.log x) ^ ((m * y + 1) * (k - 1)) /
        (((2 ^ y * y.factorial : ℕ) : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * y + 1) *
          (α + m * y + 1 : ℕ) * Real.log x ^ (m * y + 1))) atTop atTop := by
    simpa only [pow_zero, mul_one, Nat.add_assoc, alternatingZeta_one] using
      growT (m * y + 1) ((m * y + 1) * (k - 1)) 0 (m * y + 1)
        (2 ^ y * y.factorial) (by positivity) (Real.log 2) hlog2
  simp only [Nat.cast_one] at hSum hSum' hIIIh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := transS (by norm_num : (0 : ℝ) < 2)
      h₁ hIIIh'.2.1 (hMh (y + 1)) hSum'.2.2.1 (harmS (y + 1))
    refine h.congr_right ?_
    filter_upwards with x
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    field_simp
  · have h := transT (by norm_num : (0 : ℝ) < 2)
      h₁ hIIIh'.2.1 (hMh (y + 1)) hSum'.2.2.2.1 (harmT (y + 1) (by omega))
    refine h.congr_right ?_
    filter_upwards with x
    have he : (m : ℤ) * (((y + 1 : ℕ) : ℤ) - 2) + 1 = ((m * (y - 1) + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hy]
      ring
    rw [he, zpow_natCast]
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    field_simp
  · have h := transS (div_pos hz hlog2) h₂ hIIIh.1 hMo hSum.1 hOddS
    refine h.congr_right ?_
    filter_upwards with x
    rw [alternatingZeta_one, div_pow]
    field_simp [hlog2.ne']
  · have h := transT (div_pos hz hlog2) h₂ hIIIh.1 hMo hSum.2.1 hOddT
    refine h.congr_right ?_
    filter_upwards with x
    rw [alternatingZeta_one, div_pow]
    field_simp [hlog2.ne']
  · have h := transS one_pos h₃ hIIIh.2.1 (hMh y) hSum.2.2.1 (harmS y)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul]
  · have h := transT one_pos h₃ hIIIh.2.1 (hMh y) hSum.2.2.2.1 (harmT y hy)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul]
  · have h := transS (pow_pos (by norm_num : (0 : ℝ) < 2) (y - 1))
      h₄ hIIIh.2.1 (hMh y) hSum.2.2.1 (harmS y)
    refine h.congr_right ?_
    filter_upwards with x
    have hp : (2 : ℝ) ^ y = 2 ^ (y - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast
    rw [hp]
    simp only [mul_pow, div_eq_mul_inv, mul_inv]
    field_simp
  · have h := transS (pow_pos (by norm_num : (0 : ℝ) < 2) (y - 1))
      h₅ hIIIh.2.1 (hMh y) hSum.2.2.1 (harmS y)
    refine h.congr_right ?_
    filter_upwards with x
    have hp : (2 : ℝ) ^ y = 2 ^ (y - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast
    rw [hp]
    simp only [mul_pow, div_eq_mul_inv, mul_inv]
    field_simp
  · have h := transT (pow_pos (by norm_num : (0 : ℝ) < 2) (y - 1))
      h₄ hIIIh.2.1 (hMh y) hSum.2.2.2.1 (harmT y hy)
    refine h.congr_right ?_
    filter_upwards with x
    have hp : (2 : ℝ) ^ y = 2 ^ (y - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast
    rw [hp]
    simp only [mul_pow, div_eq_mul_inv, mul_inv]
    field_simp
  · have h := transT (pow_pos (by norm_num : (0 : ℝ) < 2) (y - 1))
      h₅ hIIIh.2.1 (hMh y) hSum.2.2.2.1 (harmT y hy)
    refine h.congr_right ?_
    filter_upwards with x
    have hp : (2 : ℝ) ^ y = 2 ^ (y - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast
    rw [hp]
    simp only [mul_pow, div_eq_mul_inv, mul_inv]
    field_simp
  · have h := transS one_pos
      h₆ (hIII.2.2.2 hq) (hMz (ζq + alternatingZeta q) hzp) hSum.2.2.2.2.1
      (zetaS (ζq + alternatingZeta q) hzp)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul, ζq]
  · have h := transT one_pos
      h₆ (hIII.2.2.2 hq) (hMz (ζq + alternatingZeta q) hzp) hSum.2.2.2.2.2.1
      (zetaT (ζq + alternatingZeta q) hzp)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul, ζq]
  · have h := transS one_pos
      h₇ (hIII.2.2.1 hq) (hMz (ζq - alternatingZeta q) hzm) hSum.2.2.2.2.2.2.1
      (zetaS (ζq - alternatingZeta q) hzm)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul, ζq]
  · have h := transT one_pos
      h₇ (hIII.2.2.1 hq) (hMz (ζq - alternatingZeta q) hzm) hSum.2.2.2.2.2.2.2
      (zetaT (ζq - alternatingZeta q) hzm)
    refine h.congr_right ?_
    filter_upwards with x
    simp only [one_pow, one_mul, ζq]

end MetaMathlibExt
