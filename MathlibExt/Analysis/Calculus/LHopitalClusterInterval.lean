/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Prescribing a quotient limit and the cluster interval of the derivative quotient

Two linear combinations of `x` and `x² cos(1/x)` let us choose the quotient limit
independently of the endpoints of the derivative-ratio cluster interval surrounding it.
-/

public section

open Set Filter
open scoped Topology

namespace Real

private noncomputable def wave (x : ℝ) := x ^ 2 * cos x⁻¹
private noncomputable def err (x : ℝ) := x * cos x⁻¹
private noncomputable def speed (x : ℝ) := 2 * err x + sin x⁻¹

private lemma err_zero : Tendsto err (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm (a := abs) _ (by simpa using continuous_abs.tendsto (0 : ℝ))
  intro x
  rw [err, norm_eq_abs, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one x⁻¹) (abs_nonneg x)

private lemma wave_deriv (x : ℝ) : HasDerivAt wave (speed x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [speed, err, inv_zero, sin_zero, zero_mul, mul_zero, add_zero]
    apply (err_zero.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [wave, err, smul_eq_mul, pow_two, ← mul_assoc, ht']
  · have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).mul ((hasDerivAt_inv hx).cos)
    convert h using 1
    · funext y; simp [wave, pow_two]
    · simp [speed, err, pow_two]; field_simp; ring

private lemma speed_seq {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧ Tendsto (speed ∘ u) atTop (𝓝 s) := by
  let v (n : ℕ) := arcsin s + n * (2 * π)
  have hv : Tendsto v atTop atTop := tendsto_atTop_add_const_left _ _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity : 0 < 2 * π))
  let u (n : ℕ) := (v n)⁻¹
  have hu : Tendsto u atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp hv
  have he := err_zero.comp (hu.mono_right nhdsWithin_le_nhds)
  refine ⟨u, hu, ?_⟩
  simpa [Function.comp_def, speed, u, v, sin_add_nat_mul_two_pi, sin_arcsin hs.1 hs.2] using
    (he.const_mul 2).add_const s

private lemma speed_subseq {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => speed (u (φ n))) atTop (𝓝 s) := by
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => sin (u n)⁻¹) (fun n => ⟨neg_one_le_sin _, sin_le_one _⟩)
  have he := (err_zero.comp (hu.comp hφ.tendsto_atTop)).const_mul 2
  exact ⟨s, hs, φ, hφ, by simpa [speed, Function.comp_def] using he.add hlim⟩

private noncomputable def mix (p q x : ℝ) := p * x + q * wave x

private lemma mix_deriv (p q x : ℝ) : HasDerivAt (mix p q) (p + q * speed x) x := by
  apply (((hasDerivAt_id x).const_mul p).add ((wave_deriv x).const_mul q)).congr_deriv
  simp

private lemma mix_slope (p q : ℝ) :
    Tendsto (fun x => mix p q x / x) (𝓝[≠] 0) (𝓝 p) := by
  simpa [mix, wave, speed, err, smul_eq_mul, div_eq_inv_mul] using
    (mix_deriv p q 0).tendsto_slope_zero

/-- **A quotient limit with any prescribed surrounding derivative-ratio cluster interval.**
Let $a<r<b$ be real numbers. There are differentiable real functions $f,g$ vanishing at zero
such that $g$ is nonzero and $g'>0$ sufficiently near but away from zero, and $f(x)/g(x)\to r$
as $x\to0$. The cluster values of $f'(x)/g'(x)$ as $x\downarrow0$ are exactly $[a,b]$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §4.2, Exercise 4.2.9, p. 169, asks for the forward zero-over-zero limit rule, noting
that the denominator should first be proved nonzero off the common zero. The construction
prescribing a quotient limit and all the right-hand derivative-ratio cluster values is derived
here. -/
theorem exists_lhopital_cluster_interval {a r b : ℝ} (ha : a < r) (hb : r < b) :
    ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧ f 0 = 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝[≠] 0, g x ≠ 0 ∧ 0 < deriv g x) ∧
      Tendsto (fun x => f x / g x) (𝓝[≠] 0) (𝓝 r) ∧
      ∀ y : ℝ, MapClusterPt y (𝓝[>] 0) (fun x => deriv f x / deriv g x) ↔ y ∈ Icc a b := by
  let s := b - r
  let t := r - a
  have hs : 0 < s := sub_pos.mpr hb
  have ht : 0 < t := sub_pos.mpr ha
  let F := mix (a * s + b * t) (b * t - a * s)
  let G := mix (s + t) (t - s)
  let D (z : ℝ) := s + t + (t - s) * z
  let N (z : ℝ) := a * s + b * t + (b * t - a * s) * z
  let Q (z : ℝ) := N z / D z
  have hD (z : ℝ) (hz : z ∈ Icc (-1) 1) : 0 < D z := by
    change 0 < s + t + (t - s) * z
    rcases le_or_gt s t with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr h)]
    · nlinarith [mul_le_mul_of_nonpos_left hz.2 (sub_nonpos.mpr h.le)]
  have himg : Q '' Icc (-1 : ℝ) 1 = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      constructor
      · apply (le_div_iff₀ (hD z hz)).mpr
        dsimp [N, D]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha.trans hb).le) ht.le)
          (show 0 ≤ 1 + z by linarith [hz.1])]
      · apply (div_le_iff₀ (hD z hz)).mpr
        dsimp [N, D]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha.trans hb).le) hs.le)
          (show 0 ≤ 1 - z by linarith [hz.2])]
    · have hc : ContinuousOn Q (Icc (-1) 1) :=
        (show Continuous N by fun_prop).continuousOn.div
          (show Continuous D by fun_prop).continuousOn
          (fun z hz => (hD z hz).ne')
      have h₁ : Q (-1) = a := by dsimp [Q,N,D]; apply (div_eq_iff (by linarith)).mpr; ring
      have h₂ : Q 1 = b := by dsimp [Q,N,D]; apply (div_eq_iff (by linarith)).mpr; ring
      simpa only [h₁, h₂] using intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
  have hratio (x : ℝ) : deriv F x / deriv G x = Q (speed x) := by
    rw [(mix_deriv _ _ x).deriv, (mix_deriv _ _ x).deriv]
  have hsum : 0 < s + t := add_pos hs ht
  have hG := mix_slope (s + t) (t - s)
  have hn : ∀ᶠ x in 𝓝[≠] 0, G x ≠ 0 := by
    filter_upwards [hG.eventually_const_lt hsum] with x hx
    exact fun h => by change 0 < G x / x at hx; simp [h] at hx
  have hm : |t - s| < s + t := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have he : Tendsto (fun x => (t - s) * (2 * err x)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((err_zero.mono_left nhdsWithin_le_nhds).const_mul 2).const_mul (t - s)
  refine ⟨F, G, fun x => (mix_deriv _ _ x).differentiableAt,
    fun x => (mix_deriv _ _ x).differentiableAt, by simp [F, mix, wave], by simp [G, mix, wave],
    ?_, ?_, ?_⟩
  · filter_upwards [hn, he.eventually_const_lt (sub_neg.mpr hm)] with x hx hsmall
    refine ⟨hx, ?_⟩
    rw [(mix_deriv _ _ x).deriv]; dsimp only [speed]
    have hbound : |(t - s) * sin x⁻¹| ≤ |t - s| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one x⁻¹) (abs_nonneg (t - s))
    linarith [abs_le.mp hbound |>.1, mul_add (t - s) (2 * err x) (sin x⁻¹)]
  · have h := (mix_slope (a * s + b * t) (b * t - a * s)).div hG hsum.ne'
    have hv : (a * s + b * t) / (s + t) = r := by
      apply (div_eq_iff hsum.ne').mpr; dsimp [s,t]; ring
    rw [hv] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    change (F x / x) / (G x / x) = F x / G x
    field_simp
  · intro y
    have hcont (z : ℝ) (hz : z ∈ Icc (-1) 1) : ContinuousAt Q z :=
      (show Continuous N by fun_prop).continuousAt.div (show Continuous D by fun_prop).continuousAt
        (hD z hz).ne'
    constructor
    · intro hy
      obtain ⟨u, hlim, hu⟩ := hy.exists_seq_tendsto
      obtain ⟨z, hz, φ, hφ, hsp⟩ := speed_subseq (hu.mono_right nhdsWithin_le_nhds)
      have hl := (hcont z hz).tendsto.comp hsp
      have hr := hlim.comp hφ.tendsto_atTop
      have hzy : y = Q z := tendsto_nhds_unique (by simpa [Function.comp_def, hratio] using hr) hl
      rw [hzy, ← himg]; exact ⟨z, hz, rfl⟩
    · rw [← himg]; rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu, hsp⟩ := speed_seq hz
      apply MapClusterPt.of_comp hu
      apply Tendsto.mapClusterPt
      simpa only [Function.comp_def, hratio] using (hcont z hz).tendsto.comp hsp

end Real
