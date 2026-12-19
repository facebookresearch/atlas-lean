/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp peak and integral bounds for Lipschitz functions on the unit interval

The least absolute integral compatible with a prescribed peak occurs for a clipped affine
function at an endpoint. Inverting its area gives the greatest possible peak for a fixed mass
budget, including the transition between triangular and trapezoidal profiles.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace MathlibExt.PeakMass

local notation "J" => Icc (0 : ℝ) 1
local macro "area" : term => `(fun k h : ℝ ↦ if k ≤ h then h - k / 2 else h ^ 2 / (2 * k))
local macro "height" : term => `(fun k a : ℝ ↦ if k ≤ 2 * a then a + k / 2 else √(2 * k * a))

private noncomputable def cone (k h t : ℝ) : ℝ := max 0 (h - k * t)

private lemma cone_lip (K : ℝ≥0) (h : ℝ) : LipschitzWith K (cone K h) := by
  apply LipschitzWith.const_max; apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show h - K * x - (h - K * y) = (K : ℝ) * (y - x) by ring,
    abs_mul, abs_of_nonneg K.coe_nonneg, abs_sub_comm x y]

private lemma cone_area (K : ℝ≥0) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t in (0 : ℝ)..1, cone K h t) = area K h := by
  have affine (b : ℝ) : (∫ t in (0 : ℝ)..b, h - K * t) = h * b - K * b ^ 2 / 2 := by
    have ci : Continuous (fun t : ℝ ↦ (K : ℝ) * t) := by fun_prop
    rw [integral_sub (f := fun _ : ℝ ↦ h) intervalIntegrable_const (ci.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp [smul_eq_mul]; ring
  have prefix_eq (b : ℝ) (hb : 0 ≤ b) (hkb : K * b ≤ h) :
      (∫ t in (0 : ℝ)..b, cone K h t) = h * b - K * b ^ 2 / 2 := by
    refine (integral_congr ?_).trans (affine b)
    rw [uIcc_of_le hb]; intro t ht
    exact max_eq_right (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg).trans hkb))
  by_cases hk : (K : ℝ) ≤ h
  · simpa [hk] using prefix_eq 1 zero_le_one (by simpa using hk)
  · have hK : 0 < (K : ℝ) := hh.trans_lt (lt_of_not_ge hk)
    let b := h / K
    have hb : 0 ≤ b := div_nonneg hh hK.le
    have hb₁ : b ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
    have hkb : (K : ℝ) * b = h := mul_div_cancel₀ _ hK.ne'
    have hc := (cone_lip K h).continuous
    have tail : (∫ t in b..1, cone K h t) = 0 := by
      have he : (∫ t in b..1, cone K h t) = ∫ _ in b..1, (0 : ℝ) := by
        apply integral_congr; rw [uIcc_of_le hb₁]; intro t ht
        exact max_eq_left (sub_nonpos.mpr (hkb.ge.trans (mul_le_mul_of_nonneg_left ht.1 hK.le)))
      simp [he]
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b 1),
      prefix_eq b hb hkb.le, tail]
    simp only [ite_eq_right hk, add_zero]; dsimp [b]; field_simp; ring

private lemma cone_le_mass {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzOnWith K f J)
    {x h : ℝ} (hx : x ∈ J) (hpeak : h ≤ |f x|) :
    (∫ t in (0 : ℝ)..1, cone K h t) ≤ ∫ t in (0 : ℝ)..1, |f t| := by
  have lower (t : ℝ) (ht : t ∈ J) : h - K * |x - t| ≤ |f t| := by
    have hh := (le_abs_self (|f x| - |f t|)).trans (abs_abs_sub_abs_le_abs_sub (f x) (f t))
    have hd := hf.dist_le_mul x hx t ht
    simp only [Real.dist_eq] at hd; linarith
  have hc := (cone_lip K h).continuous
  have hleft : Icc 0 x ⊆ J := Icc_subset_Icc le_rfl hx.2
  have hright : Icc x 1 ⊆ J := Icc_subset_Icc hx.1 le_rfl
  have il := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1
    (hf.continuousOn.abs.mono hleft)
  have ir := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2
    (hf.continuousOn.abs.mono hright)
  have l : (∫ t in (0 : ℝ)..x, cone K h t) ≤ ∫ t in (0 : ℝ)..x, |f t| := by
    have hreflect := integral_comp_sub_left (a := (0 : ℝ)) (b := x) (cone K h) x
    simp only [sub_self, sub_zero] at hreflect; rw [← hreflect]
    have cg : Continuous (fun t ↦ cone K h (x - t)) := hc.comp (continuous_const.sub continuous_id)
    apply integral_mono_on hx.1 (cg.intervalIntegrable _ _) il
    intro t ht; apply max_le (abs_nonneg _)
    simpa only [abs_of_nonneg (sub_nonneg.mpr ht.2)] using lower t (hleft ht)
  have r : (∫ t in x..1, cone K h t) ≤ ∫ t in x..1, |f t| := by
    apply integral_mono_on hx.2 (hc.intervalIntegrable _ _) ir
    intro t ht; apply max_le (abs_nonneg _)
    have hl := lower t (hright ht)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)] at hl
    nlinarith [mul_nonneg K.coe_nonneg hx.1]
  have hcadd := integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable (μ := volume) x 1)
  simpa only [hcadd, integral_add_adjacent_intervals il ir] using add_le_add l r

/-- **The least absolute integral of a Lipschitz function with a prescribed peak.**
For $K,H\ge0$, among real $K$-Lipschitz functions on $[0,1]$ with $|f(x)|\ge H$ somewhere,
the least value of $\int_0^1|f|$ is $H-K/2$ if $K\le H$ and $H^2/(2K)$ otherwise.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.8,
p. 243, https://www.jirka.org/ra/, concerns absolute integrals under uniform convergence.
The Lipschitz extremal problem is separate. -/
theorem isLeast_mass_of_lipschitz_peak (K : ℝ≥0) {H : ℝ} (hH : 0 ≤ H) :
    IsLeast {m : ℝ | ∃ f : ℝ → ℝ, LipschitzOnWith K f J ∧ (∃ x ∈ J, H ≤ |f x|) ∧
      (∫ t in (0 : ℝ)..1, |f t|) = m} (area K H) := by
  refine ⟨⟨cone K H, (cone_lip K H).lipschitzOnWith, ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩, ?_⟩,
    fun m ⟨f, hf, ⟨x, hx, hp⟩, hm⟩ ↦ ?_⟩
  · simp [cone, hH, abs_of_nonneg hH]
  · have habs (t : ℝ) : |cone K H t| = cone K H t := abs_of_nonneg (le_max_left _ _)
    simp_rw [habs]; exact cone_area K hH
  · rw [← hm, ← cone_area K hH]; exact cone_le_mass hf hx hp

private lemma area_le_iff {k h a : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    area k h ≤ a ↔ h ≤ height k a := by
  dsimp only
  split_ifs with hkh hka hka
  · constructor <;> intro H <;> linarith
  · have hkpos : 0 < k := by linarith
    have hs := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk) ha)
    have hlt : √(2 * k * a) < k := by
      nlinarith [mul_pos hkpos (show 0 < k - 2 * a by linarith), Real.sqrt_nonneg (2*k*a)]
    constructor <;> intro H <;> linarith
  · have hkpos : 0 < k := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 2*k)]
    have hh₂ : h ^ 2 ≤ k ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hkh)) (add_nonneg hk hh)]
    constructor <;> intro H <;> nlinarith [mul_nonneg hk (show 0 ≤ 2*a-k by linarith)]
  · have hkpos : 0 < k := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 2*k), Real.le_sqrt hh (by positivity)]
    constructor <;> intro H <;> nlinarith

/-- **The largest Lipschitz peak under an absolute integral budget is attained.**
For real functions on $[0,1]$ with Lipschitz constant at most $K\ge0$ and absolute integral at
most $A\ge0$, the greatest attainable value of $|f(x)|$ is $A+K/2$ if $K\le2A$ and
$\sqrt{2KA}$ otherwise.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.8,
p. 243, https://www.jirka.org/ra/. The sharp inverse bound is not the exercise's conclusion. -/
theorem isGreatest_peak_of_mass_budget (K : ℝ≥0) {A : ℝ} (hA : 0 ≤ A) :
    IsGreatest {h : ℝ | ∃ f : ℝ → ℝ, LipschitzOnWith K f J ∧
      (∫ t in (0 : ℝ)..1, |f t|) ≤ A ∧ ∃ x ∈ J, |f x| = h} (height K A) := by
  let H := height (K : ℝ) A
  have hn : 0 ≤ H := by dsimp [H]; split <;> positivity
  obtain ⟨f, hf, ⟨x, hx, hfx⟩, hm⟩ := (isLeast_mass_of_lipschitz_peak K hn).1
  have harea : area (K : ℝ) H ≤ A := (area_le_iff K.coe_nonneg hn hA).mpr le_rfl
  have bound {g : ℝ → ℝ} (hg : LipschitzOnWith K g J) (h : (∫ t in (0 : ℝ)..1, |g t|) ≤ A)
      {y : ℝ} (hy : y ∈ J) : |g y| ≤ H := by
    apply (area_le_iff K.coe_nonneg (abs_nonneg _) hA).mp
    exact ((isLeast_mass_of_lipschitz_peak K (abs_nonneg (g y))).2
      ⟨g, hg, ⟨y, hy, le_rfl⟩, rfl⟩).trans h
  refine ⟨⟨f, hf, hm.le.trans harea, x, hx, le_antisymm (bound hf (hm.le.trans harea) hx) hfx⟩,
    fun h ⟨g, hg, hb, y, hy, he⟩ ↦ ?_⟩
  exact he ▸ bound hg hb hy

private lemma height_bounds {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) :
    a ≤ height k a ∧ 2 * k * a ≤ (height k a) ^ 2 ∧ height k a ≤ 2 * a + √(2 * k * a) := by
  dsimp only
  split_ifs with h
  · refine ⟨by linarith, by nlinarith [sq_nonneg (a - k / 2)], ?_⟩
    linarith [Real.sqrt_nonneg (2 * k * a)]
  · have h₂ := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk) ha)
    refine ⟨Real.le_sqrt_of_sq_le ?_, h₂.ge, by linarith⟩
    nlinarith [mul_nonneg ha (show 0 ≤ k - 2 * a by linarith), sq_nonneg a]

/-- **Two scalar limits characterize when integral and slope budgets force uniform decay.**
Let $A_n,K_n$ be nonnegative. Every sequence of real functions on $[0,1]$ whose $n$th term has
Lipschitz constant at most $K_n$ and absolute integral at most $A_n$ tends uniformly to zero
if and only if both $A_n$ and $K_n A_n$ tend to zero.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.8, p. 243,
https://www.jirka.org/ra/, asks for convergence of absolute integrals given uniform convergence.
The criterion here goes in the opposite direction under Lipschitz bounds. -/
theorem uniform_decay_iff_mass_and_slope_product (K A : ℕ → ℝ≥0) :
    (∀ f : ℕ → ℝ → ℝ, (∀ n, LipschitzOnWith (K n) (f n) J) →
      (∀ n, (∫ t in (0 : ℝ)..1, |f n t|) ≤ A n) → TendstoUniformlyOn f 0 atTop J) ↔
      Tendsto (fun n ↦ (A n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (K n : ℝ) * A n) atTop (𝓝 0) := by
  classical
  let H (n : ℕ) := height (K n : ℝ) (A n : ℝ)
  have hb (n : ℕ) := height_bounds (K n).coe_nonneg (A n).coe_nonneg
  have hH (n : ℕ) : 0 ≤ H n := (A n).coe_nonneg.trans (hb n).1
  constructor
  · intro hall
    choose f hf hm x hx he using fun n ↦ (isGreatest_peak_of_mass_budget (K n) (A n).coe_nonneg).1
    have hu := Metric.tendstoUniformlyOn_iff.mp (hall f hf hm)
    have hlim : Tendsto H atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [hu ε hε] with n hn
      have h := hn (x n) (hx n)
      simpa only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, he, dist_zero_right,
        abs_of_nonneg (hH n)] using h
    refine ⟨squeeze_zero (fun n ↦ (A n).coe_nonneg) (fun n ↦ (hb n).1) hlim, ?_⟩
    have hle (n : ℕ) : (K n : ℝ) * A n ≤ H n ^ 2 := by
      have h : 2 * (K n : ℝ) * A n ≤ H n ^ 2 := (hb n).2.1
      linarith [mul_nonneg (K n).coe_nonneg (A n).coe_nonneg]
    exact squeeze_zero (fun n ↦ mul_nonneg (K n).coe_nonneg (A n).coe_nonneg) hle
      (by simpa using hlim.pow 2)
  · rintro ⟨hA, hKA⟩ f hf hm
    have hr : Tendsto (fun n ↦ √(2 * (K n : ℝ) * A n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_assoc, mul_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hKA.const_mul 2)
    have hlim : Tendsto H atTop (𝓝 0) := squeeze_zero hH (fun n ↦ (hb n).2.2)
      (by simpa using (hA.const_mul 2).add hr)
    apply Metric.tendstoUniformlyOn_iff.mpr; intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with n hn x hx
    have h : |f n x| ≤ H n := (isGreatest_peak_of_mass_budget (K n) (A n).coe_nonneg).2
      ⟨f n, hf n, hm n, x, hx, rfl⟩
    simpa only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] using h.trans_lt hn

end MathlibExt.PeakMass
