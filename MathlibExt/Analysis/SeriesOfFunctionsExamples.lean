/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Examples for uniform convergence of series of functions

The dilated sines $2^{-n}\sin(2^nx)$ tend to zero uniformly, and so do the tails of their series,
while at the dyadic multiples of $2\pi$ the derivatives keep the value $1$ from some index on.
Uniform convergence of a series does not force summability of the uniform norms, a series of
increasing functions on the unit interval converging pointwise converges uniformly, and
$\sum_{n\ge1}e^{-nx}$ is differentiable for $x>0$.
-/

public section

open Filter Set Topology Finset

namespace Real

/-- Dyadic multiples of `2π`. -/
private def dyadic : Set ℝ := {x | ∃ (k : ℤ) (m : ℕ), x = k * (2 * π) / 2 ^ m}

private theorem dense_dyadic : Dense dyadic := by
  rw [dense_iff_exists_between]
  intro a b hab
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hab) hpi)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hstep : 2 * π / 2 ^ m < b - a := by
    rw [one_div_pow, lt_div_iff₀ hpi] at hm
    calc 2 * π / 2 ^ m = 1 / 2 ^ m * (2 * π) := by ring
      _ < b - a := hm
  set k : ℤ := ⌊a * 2 ^ m / (2 * π)⌋ + 1
  refine ⟨k * (2 * π) / 2 ^ m, ⟨k, m, rfl⟩, ?_, ?_⟩
  · have hk : a * 2 ^ m / (2 * π) < k := by
      simp only [k]; push_cast; exact Int.lt_floor_add_one _
    rw [lt_div_iff₀ h2m]
    rw [div_lt_iff₀ hpi] at hk
    linarith
  · have hk : (k : ℝ) ≤ a * 2 ^ m / (2 * π) + 1 := by
      simp only [k]; push_cast; linarith [Int.floor_le (a * 2 ^ m / (2 * π))]
    have h1 : (k : ℝ) * (2 * π) / 2 ^ m ≤ a + 2 * π / 2 ^ m := by
      rw [div_le_iff₀ h2m, add_mul, div_mul_cancel₀ _ h2m.ne']
      have := mul_le_mul_of_nonneg_right hk hpi.le
      rw [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
      linarith
    linarith

private theorem cos_dyadic {x : ℝ} (hx : x ∈ dyadic) :
    ∀ᶠ n : ℕ in atTop, cos (2 ^ n * x) = 1 := by
  obtain ⟨k, m, rfl⟩ := hx
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : (2 : ℝ) ^ (m + j) * (k * (2 * π) / 2 ^ m) = ((k * 2 ^ j : ℤ) : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [this, cos_int_mul_two_pi]

private theorem hasDerivAt_dilated_sine (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) ^ n * sin (2 ^ n * y)) (cos (2 ^ n * x)) x := by
  have h := ((hasDerivAt_id x).const_mul ((2 : ℝ) ^ n)).sin.const_mul ((1 / 2 : ℝ) ^ n)
  convert h using 1
  · simp
  · simp only [id_eq, mul_one]
    rw [mul_comm (cos _), ← mul_assoc, ← mul_pow]
    norm_num

/-- **Dilated sines: uniform convergence with derivatives tending to one on a dense set.** The
functions $f_n(x)=2^{-n}\sin(2^nx)$ converge to $0$ uniformly on $\mathbb R$, and there is a
dense set $D\subseteq\mathbb R$ such that $f_n'(x)\to1$ for every $x\in D$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.2.4(a), p. 152, https://www.jirka.org/ra/. -/
theorem tendstoUniformly_dilated_sine_and_dense_deriv_limit :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ (1 / 2 : ℝ) ^ n * sin (2 ^ n * x)) 0 atTop ∧
      ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D, Tendsto
        (fun n : ℕ ↦ deriv (fun y : ℝ ↦ (1 / 2 : ℝ) ^ n * sin (2 ^ n * y)) x) atTop (𝓝 1) := by
  refine ⟨?_, dyadic, dense_dyadic, fun x hx ↦ ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n)]
    calc (1 / 2 : ℝ) ^ n * |sin (2 ^ n * x)| ≤ (1 / 2) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
      _ ≤ (1 / 2) ^ N := by
          rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cos_dyadic hx] with n hn
    rw [(hasDerivAt_dilated_sine n x).deriv, hn]

/-- **A uniformly convergent series of dilated sines with divergent differentiated sums.** The
partial sums $S_N(x)=\sum_{n=1}^{N}2^{-n}\sin(2^nx)$ converge uniformly on $\mathbb R$ to a
continuous function, and there is a dense set $D\subseteq\mathbb R$ such that for every
$x\in D$ the sequence $S_N'(x)$ has no finite limit.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.2.4(b), p. 152, https://www.jirka.org/ra/. -/
theorem tendstoUniformly_sum_dilated_sine_and_dense_divergence :
    ∃ F : ℝ → ℝ, Continuous F ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ ∑ n ∈ Finset.range N,
        (1 / 2 : ℝ) ^ (n + 1) * sin (2 ^ (n + 1) * x)) F atTop ∧
      ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D, ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ deriv (fun y : ℝ ↦
        ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * sin (2 ^ (n + 1) * y)) x) atTop (𝓝 L) := by
  have hu : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hb : ∀ (n : ℕ) (x : ℝ), ‖(1 / 2 : ℝ) ^ (n + 1) * sin (2 ^ (n + 1) * x)‖ ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
    intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  refine ⟨fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * sin (2 ^ (n + 1) * x),
    continuous_tsum (fun n ↦ by fun_prop) hu hb, tendstoUniformly_tsum_nat hu hb,
    dyadic, dense_dyadic, fun x hx ↦ ?_⟩
  rintro ⟨L, hL⟩
  have hderiv : ∀ N : ℕ, deriv (fun y : ℝ ↦ ∑ n ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (n + 1) * sin (2 ^ (n + 1) * y)) x =
      ∑ n ∈ Finset.range N, cos (2 ^ (n + 1) * x) :=
    fun N ↦ (HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_dilated_sine (n + 1) x).deriv
  simp_rw [hderiv] at hL
  -- from some index on every term equals one, so the partial sums are unbounded
  obtain ⟨m, hm⟩ := eventually_atTop.mp (cos_dyadic hx)
  have hlow : ∀ N : ℕ, (N : ℝ) - 2 * m ≤ ∑ n ∈ Finset.range N, cos (2 ^ (n + 1) * x) := by
    intro N
    rcases le_or_gt N m with hNm | hNm
    · calc (N : ℝ) - 2 * m ≤ -N := by
            have : (N : ℝ) ≤ m := by exact_mod_cast hNm
            linarith
        _ = ∑ n ∈ Finset.range N, (-1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Finset.range N, cos (2 ^ (n + 1) * x) :=
            sum_le_sum fun n _ ↦ neg_one_le_cos _
    · rw [← sum_range_add_sum_Ico _ hNm.le]
      have h1 : ∑ n ∈ Finset.range m, (-1 : ℝ) ≤ ∑ n ∈ Finset.range m, cos (2 ^ (n + 1) * x) :=
        sum_le_sum fun n _ ↦ neg_one_le_cos _
      have h2 : ∑ n ∈ Ico m N, cos (2 ^ (n + 1) * x) = ∑ n ∈ Ico m N, (1 : ℝ) :=
        sum_congr rfl fun n hn ↦ hm (n + 1) (by have := (mem_Ico.mp hn).1; omega)
      rw [h2]
      simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, mul_neg, mul_one] at h1 ⊢
      rw [Nat.cast_sub hNm.le]
      linarith
  have htop : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, cos (2 ^ (n + 1) * x)) atTop atTop :=
    tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop htop L hL

/-- Disjoint bumps of height `1 / (n + 1)` on `(1 / (n + 2), 1 / (n + 1))`. -/
private noncomputable def bumpTerm (n : ℕ) (x : ℝ) : ℝ :=
  if 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) then 1 / ((n : ℝ) + 1) else 0

private theorem bumpTerm_eq_zero_of_ne {n m : ℕ} {x : ℝ} (hne : n ≠ m)
    (hn : 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1)) : bumpTerm m x = 0 := by
  unfold bumpTerm
  rw [ite_eq_right]
  rintro ⟨hm1, hm2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · -- `m ≥ n + 1`, so `x < 1 / (m + 1) ≤ 1 / (n + 2) < x`
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ m + 1))
    linarith
  · have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 1))
    linarith

private theorem bumpTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ bumpTerm n x := by
  unfold bumpTerm; split_ifs <;> positivity

private theorem summable_bumpTerm (x : ℝ) : Summable (fun n ↦ bumpTerm n x) := by
  by_cases h : ∃ n : ℕ, 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1)
  · obtain ⟨n, hn⟩ := h
    exact summable_of_ne_finset_zero (s := {n}) fun m hm ↦
      bumpTerm_eq_zero_of_ne (fun h ↦ hm (by simp [h])) hn
  · push Not at h
    refine summable_zero.congr fun n ↦ ?_
    unfold bumpTerm
    rw [ite_eq_right (by have := h n; intro hh; linarith [this hh.1])]

/-- **The converse of the Weierstrass M-test fails.** For $n\ge1$ let $f_n:[0,1]\to\mathbb R$
equal $1/n$ on the open interval $(1/(n+1),1/n)$ and $0$ elsewhere. Then $\sum_n f_n$ converges
uniformly on $[0,1]$, while $\sum_n\|f_n\|_{[0,1]}$ diverges, where
$\|f_n\|_{[0,1]}=\sup_{x\in[0,1]}|f_n(x)|$. The functions are indexed here from $0$, with
$f_{n+1}$ written as the $n$-th term.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.2.8, p. 152, https://www.jirka.org/ra/. -/
theorem tendstoUniformlyOn_sum_bumps_and_not_summable_sup :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) ↦ ∑ n ∈ Finset.range N,
      (if 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) then 1 / ((n : ℝ) + 1) else 0))
      (fun x ↦ ∑' n : ℕ,
        (if 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) then 1 / ((n : ℝ) + 1) else 0))
      atTop (Icc 0 1) ∧
    ¬ Summable (fun n : ℕ ↦ sSup ((fun x ↦
      |if 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) then 1 / ((n : ℝ) + 1) else 0|) ''
        Icc 0 1)) := by
  change TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, bumpTerm n x)
    (fun x ↦ ∑' n, bumpTerm n x) atTop (Icc 0 1) ∧
    ¬ Summable (fun n : ℕ ↦ sSup ((fun x ↦ |bumpTerm n x|) '' Icc 0 1))
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with K hK x _
    rw [Real.dist_eq, ← (summable_bumpTerm x).sum_add_tsum_nat_add K, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun n ↦ bumpTerm_nonneg _ _)]
    by_cases h : ∃ n : ℕ, 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1)
    · obtain ⟨n, hn⟩ := h
      by_cases hnK : K ≤ n
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnK
        rw [tsum_eq_single j fun i hi ↦ bumpTerm_eq_zero_of_ne (by omega) hn]
        unfold bumpTerm
        rw [add_comm j K, ite_eq_left hn]
        have hNK : (N : ℝ) ≤ K := by exact_mod_cast hK
        have hj : (0 : ℝ) ≤ j := j.cast_nonneg
        calc 1 / (((K + j : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
          _ < ε := hN
      · rw [tsum_congr fun i ↦ bumpTerm_eq_zero_of_ne (by omega) hn, tsum_zero]
        exact hε
    · push Not at h
      rw [tsum_congr fun i ↦ show bumpTerm (i + K) x = 0 by
        unfold bumpTerm; rw [ite_eq_right (by intro hh; linarith [h (i + K) hh.1])], tsum_zero]
      exact hε
  · have hsup : ∀ n : ℕ, sSup ((fun x ↦ |bumpTerm n x|) '' Icc 0 1) = 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      refine IsGreatest.csSup_eq ⟨⟨(1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) / 2, ⟨by positivity,
        ?_⟩, ?_⟩, ?_⟩
      · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
        linarith
      · beta_reduce
        unfold bumpTerm
        rw [ite_eq_left ⟨by linarith, by linarith⟩, abs_of_pos (by positivity)]
      · rintro _ ⟨x, _, rfl⟩
        beta_reduce
        unfold bumpTerm
        split_ifs
        · rw [abs_of_pos (by positivity)]
        · rw [abs_zero]; positivity
    simp_rw [hsup]
    have h := Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1] at h
    simpa using h

/-- **Pointwise convergence of series of increasing functions is uniform on the unit interval.**
Let $f_n:[0,1]\to\mathbb R$ be increasing functions and $F:[0,1]\to\mathbb R$ such that the
partial sums $\sum_{n<N}f_n(x)$ converge to $F(x)$ for every $x\in[0,1]$. Then these partial
sums converge to $F$ uniformly on $[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.2.9, p. 152, https://www.jirka.org/ra/. -/
theorem tendstoUniformlyOn_partialSums_of_monotoneOn {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Icc 0 1))
    (h : ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n x) atTop (𝓝 (F x))) :
    TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, f n x) F atTop (Icc 0 1) := by
  let S (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, f n x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the tails `F - S N` are limits of finite sums of increasing functions
  have tailLim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (N : ℕ) :
      Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, f (N + j) x) atTop (𝓝 (F x - S N x)) := by
    have h' := ((h x hx).comp (tendsto_add_atTop_nat N)).sub_const (S N x)
    refine h'.congr fun M ↦ ?_
    change (∑ n ∈ Finset.range (M + N), f n x) - (∑ n ∈ Finset.range N, f n x) = _
    rw [Nat.add_comm M N, sum_range_add, add_sub_cancel_left]
  have monoTail (N : ℕ) : MonotoneOn (fun x ↦ F x - S N x) (Icc 0 1) := by
    intro x hx y hy hxy
    apply le_of_tendsto_of_tendsto' (tailLim x hx N) (tailLim y hy N)
    exact fun M ↦ sum_le_sum fun j _ ↦ hmono (N + j) hx hy hxy
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(h 0 h0).eventually (Metric.ball_mem_nhds _ hε),
    (h 1 h1).eventually (Metric.ball_mem_nhds _ hε)] with N hN0 hN1
  intro x hx
  change dist (F x) (S N x) < ε
  have hlo := monoTail N h0 hx hx.1
  have hup := monoTail N hx h1 hx.2
  change dist (S N 0) (F 0) < ε at hN0
  change dist (S N 1) (F 1) < ε at hN1
  simp only [Real.dist_eq, abs_lt] at *
  constructor <;> linarith

/-- **The series of decaying exponentials is differentiable.** For every $x>0$ the series
$\sum_{n=1}^{\infty}e^{-nx}$ converges, and its sum is a differentiable function of $x$ on
$(0,\infty)$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.2.10, p. 152, https://www.jirka.org/ra/. -/
theorem summable_and_differentiableOn_tsum_exp_neg :
    (∀ x : ℝ, 0 < x → Summable (fun n : ℕ ↦ exp (-((n : ℝ) + 1) * x))) ∧
      DifferentiableOn ℝ (fun x ↦ ∑' n : ℕ, exp (-((n : ℝ) + 1) * x)) (Ioi 0) := by
  have hrw : ∀ (x : ℝ) (n : ℕ), exp (-((n : ℝ) + 1) * x) = exp (-x) * exp (-x) ^ n := by
    intro x n
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  have hr : ∀ x : ℝ, 0 < x → exp (-x) < 1 := fun x hx ↦ exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∀ x : ℝ, 0 < x → Summable (fun n : ℕ ↦ exp (-x) ^ n) := fun x hx ↦
    summable_geometric_of_lt_one (exp_pos _).le (hr x hx)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp_rw [hrw x]
    exact (hgeom x hx).mul_left _
  · have heq : EqOn (fun x ↦ ∑' n : ℕ, exp (-((n : ℝ) + 1) * x))
        (fun x ↦ exp (-x) * (1 - exp (-x))⁻¹) (Ioi 0) := by
      intro x hx
      simp only
      simp_rw [hrw x]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le (hr x hx)]
    refine DifferentiableOn.congr ?_ heq
    intro x hx
    have hne : 1 - exp (-x) ≠ 0 := (sub_pos.mpr (hr x hx)).ne'
    exact (DifferentiableAt.mul (by fun_prop) ((by fun_prop :
      DifferentiableAt ℝ (fun y : ℝ ↦ 1 - exp (-y)) x).inv hne)).differentiableWithinAt

end Real
