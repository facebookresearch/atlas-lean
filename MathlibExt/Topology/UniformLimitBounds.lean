/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Boundedness and Lipschitz bounds under pointwise and uniform limits

Peaks of height one at distinct points do not obstruct pointwise convergence to zero but do
obstruct uniform convergence. A uniformly convergent sequence with bounded limit is eventually
bounded, and a common bound or a common Lipschitz constant passes to a pointwise limit. A common
Lipschitz constant is needed: Lipschitz functions can converge uniformly to $\sqrt x$.
-/

public section

open Filter Set Topology

namespace Real

/-- **Unit peaks at distinct points allow pointwise convergence to zero.** There are functions
$f_n:[0,1]\to\mathbb R$ and distinct points $x_n\in[0,1]$ with $f_n(x_n)=1$ for all $n$ such that
$f_n(x)\to0$ for every $x\in[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.10(a), p. 233,
https://www.jirka.org/ra/. -/
theorem exists_unit_peaks_tendsto_zero :
    ∃ (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ), Function.Injective x ∧ (∀ n, x n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, f n (x n) = 1) ∧ ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n y) atTop (𝓝 0) := by
  refine ⟨fun n ↦ ({1 / ((n : ℝ) + 1)} : Set ℝ).indicator 1, fun n ↦ 1 / ((n : ℝ) + 1),
    fun m n h ↦ ?_, fun n ↦ ⟨by positivity, ?_⟩, fun n ↦ by simp, fun y _ ↦ ?_⟩
  · have h' : (m : ℝ) + 1 = n + 1 := by
      have := h
      simp only [one_div, inv_inj] at this
      exact this
    exact_mod_cast (add_right_cancel h')
  · rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  · refine tendsto_const_nhds.congr' ?_
    by_cases hy : y = 0
    · refine Eventually.of_forall fun n ↦ ?_
      change (0 : ℝ) = ({1 / ((n : ℝ) + 1)} : Set ℝ).indicator 1 y
      rw [indicator_of_notMem]
      rw [mem_singleton_iff, hy]
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_ne (Ne.symm hy)]
        with n hn
      rw [indicator_of_notMem (by rw [mem_singleton_iff]; exact fun h ↦ hn h.symm)]

/-- **Unit peaks at distinct points prevent uniform convergence to zero.** There are no
functions $f_n:[0,1]\to\mathbb R$ and distinct points $x_n\in[0,1]$ with $f_n(x_n)=1$ for all
$n$ such that $f_n\to0$ uniformly on $[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.10(b), p. 233,
https://www.jirka.org/ra/. -/
theorem not_exists_unit_peaks_tendstoUniformlyOn_zero :
    ¬ ∃ (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ), Function.Injective x ∧ (∀ n, x n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, f n (x n) = 1) ∧ TendstoUniformlyOn f 0 atTop (Icc (0 : ℝ) 1) := by
  rintro ⟨f, x, -, hx, h1, hu⟩
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  have := hn (x n) (hx n)
  rw [Pi.zero_apply, h1, dist_zero_left, norm_one] at this
  exact lt_irrefl _ this

variable {α : Type*}

/-- **Uniform limits that are bounded have eventually bounded approximants.** Let $S$ be a set
and let $f_n:S\to\mathbb R$ converge uniformly on $S$ to a bounded function $f$. Then there is
$N$ such that $f_n$ is bounded on $S$ for every $n\ge N$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.12, p. 233,
https://www.jirka.org/ra/. -/
theorem eventually_bounded_of_tendstoUniformlyOn {f : ℕ → α → ℝ} {F : α → ℝ} {S : Set α}
    (hu : TendstoUniformlyOn f F atTop S) (hb : ∃ B, ∀ x ∈ S, |F x| ≤ B) :
    ∃ N, ∀ n ≥ N, ∃ B, ∀ x ∈ S, |f n x| ≤ B := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos)
  refine ⟨N, fun n hn ↦ ⟨B + 1, fun x hx ↦ ?_⟩⟩
  have h := hN n hn x hx
  rw [Real.dist_eq, abs_sub_comm] at h
  have := abs_sub_abs_le_abs_sub (f n x) (F x)
  linarith [hB x hx]

/-- **A uniform bound passes to a pointwise limit.** Let $S$ be a set, $B$ a real number, and
$f_n:S\to\mathbb R$ with $|f_n(x)|\le B$ for all $n$ and $x\in S$. If $f_n\to f$ pointwise on
$S$, then $|f(x)|\le B$ for all $x\in S$; in particular $f$ is bounded.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.13, p. 233,
https://www.jirka.org/ra/; the exercise asks for boundedness of $f$, and the bound $B$ itself
is derived here. -/
theorem abs_le_of_tendsto_of_abs_le {f : ℕ → α → ℝ} {F : α → ℝ} {S : Set α} {B : ℝ}
    (hB : ∀ n, ∀ x ∈ S, |f n x| ≤ B)
    (hp : ∀ x ∈ S, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) : ∀ x ∈ S, |F x| ≤ B :=
  fun x hx ↦ le_of_tendsto' (hp x hx).abs fun n ↦ hB n x hx

/-- **Lipschitz functions converging uniformly to a non-Lipschitz function.** There are
functions $f_n:[0,1]\to\mathbb R$, each Lipschitz on $[0,1]$, converging uniformly on $[0,1]$ to
$x\mapsto\sqrt x$, which is not Lipschitz on $[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.18(a), p. 245,
https://www.jirka.org/ra/. -/
theorem exists_lipschitz_tendstoUniformlyOn_sqrt :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ∃ K, LipschitzOnWith K (f n) (Icc 0 1)) ∧
      TendstoUniformlyOn f (fun x ↦ √x) atTop (Icc 0 1) ∧
      ¬ ∃ K, LipschitzOnWith K (fun x : ℝ ↦ √x) (Icc 0 1) := by
  refine ⟨fun n x ↦ √(x + 1 / ((n : ℝ) + 1)), fun n ↦ ?_, ?_, ?_⟩
  · set c : ℝ := 1 / ((n : ℝ) + 1) with hc
    have hc0 : 0 < c := by positivity
    have hsc : 0 < √c := sqrt_pos.mpr hc0
    refine ⟨_, LipschitzOnWith.of_dist_le' (K := 1 / (2 * √c)) fun x hx y hy ↦ ?_⟩
    have hxc : √c ≤ √(x + c) := sqrt_le_sqrt (by linarith [hx.1])
    have hyc : √c ≤ √(y + c) := sqrt_le_sqrt (by linarith [hy.1])
    have hprod : (√(x + c) - √(y + c)) * (√(x + c) + √(y + c)) = x - y := by
      have h1 := sq_sqrt (show 0 ≤ x + c by linarith [hx.1])
      have h2 := sq_sqrt (show 0 ≤ y + c by linarith [hy.1])
      nlinarith [h1, h2]
    rw [Real.dist_eq, Real.dist_eq, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    have habs := congrArg abs hprod
    rw [abs_mul, abs_of_pos (by linarith : 0 < √(x + c) + √(y + c))] at habs
    nlinarith [abs_nonneg (√(x + c) - √(y + c))]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sqrt_zero] at h
      exact h
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc0 : 0 ≤ c := by positivity
    have hlow : √x ≤ √(x + c) := sqrt_le_sqrt (by linarith)
    have hup : √(x + c) ≤ √x + √c := by
      rw [← sqrt_sq (add_nonneg (sqrt_nonneg x) (sqrt_nonneg c))]
      refine sqrt_le_sqrt ?_
      nlinarith [sq_sqrt hx.1, sq_sqrt hc0, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg c)]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rintro ⟨K, hK⟩
    set t : ℝ := 1 / (4 * ((K : ℝ) + 1) ^ 2) with ht
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      nlinarith
    have hsq : √t = 1 / (2 * ((K : ℝ) + 1)) := by
      rw [ht, show (4 : ℝ) * ((K : ℝ) + 1) ^ 2 = (2 * ((K : ℝ) + 1)) ^ 2 by ring, one_div,
        sqrt_inv, sqrt_sq (by positivity), one_div]
    have h := hK.dist_le_mul t ⟨ht0.le, ht1⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [Real.dist_eq, Real.dist_eq, sqrt_zero, sub_zero, sub_zero, abs_of_nonneg (sqrt_nonneg _),
      abs_of_pos ht0, hsq, ht] at h
    rw [div_le_iff₀ (by positivity)] at h
    have : (K : ℝ) * (1 / (4 * ((K : ℝ) + 1) ^ 2)) * (2 * ((K : ℝ) + 1)) =
        (K : ℝ) / (2 * ((K : ℝ) + 1)) := by
      field_simp
      ring
    rw [this, le_div_iff₀ (by positivity)] at h
    linarith

/-- **A common Lipschitz constant passes to a pointwise limit.** Let $S\subseteq\mathbb R$,
$K\ge0$, and let $f_n:S\to\mathbb R$ all be Lipschitz on $S$ with constant $K$. If $f_n\to f$
pointwise on $S$, then $f$ is Lipschitz on $S$ with constant $K$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.18(b), p. 245,
https://www.jirka.org/ra/. -/
theorem lipschitzOnWith_of_tendsto {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {S : Set ℝ} {K : NNReal}
    (hL : ∀ n, LipschitzOnWith K (f n) S)
    (hp : ∀ x ∈ S, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) : LipschitzOnWith K F S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    le_of_tendsto' ((hp x hx).dist (hp y hy)) fun n ↦ (hL n).dist_le_mul x hx y hy

end Real
