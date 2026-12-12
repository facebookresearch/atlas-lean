/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsConformalBound
public import MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The Bañuelos–Janakiraman bound `‖B‖_p ≤ 1.575 (p - 1)` for `p ≥ 2`

The Beurling–Ahlforsh transform `B` is an isometry of `L²` up to a unimodular Fourier multiplier,
so `‖B‖₂ ≤ 1` (`isBound_two_one`), and `‖B‖_r ≤ √(2r(r-1))` for `r ≥ 2`
(`isBound_sqrt_two_mul_mul_sub_one`, the conformal-martingale bound). Riesz–Thorin between `2`
and `r = 11/2` (where `2r(r-1) = 99/2`) gives `‖B‖_p ≤ (99/2)^{θ/2}` with
`θ = 11(p-2)/(7p)`, and an exact rational certificate shows `(99/2)^{θ/2} ≤ 1.575 (p - 1)` on
`2 ≤ p ≤ 11/2`. For `p ≥ 11/2` the conformal bound itself is below `1.575 (p - 1)`.

The interpolation runs on step functions (`RieszThorinStep.norm_integral_mul_le_interp`), is
passed to `C_c^∞` by simple-function approximation in `L²`, `L^p` and `L^q` at once, and to all of
`L^p` by complex duality (`eLpNorm_le_of_forall_norm_integral_mul_conj_le`) and the density transfer
`isBound_of_smooth_bound`. No constant is lost anywhere.

## Main results

* `isBound_two_one`: `‖Bf‖₂ ≤ ‖f‖₂`.
* `norm_integral_beurlingTransform_simple_le`: Riesz–Thorin for `B` on simple functions.
* `isBound_interp`: `IsBound p ((99/2)^{11(p-2)/(14p)})` for `2 < p < 11/2`.
* `rpow_interp_le`: `(99/2)^{11(p-2)/(14p)} ≤ 1.575 (p - 1)` for `2 ≤ p ≤ 11/2`.
* `isBound_banuelosJanakiraman_of_two_le`: `IsBound p (1.575 (p* - 1))` for every `p ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BeurlingAhlforsInterpolation

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsConformalBound
open MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep

/-! ### The `L²` bound `‖B‖₂ ≤ 1` -/

lemma norm_conj_div_le_one (ξ : ℂ) : ‖conj ξ / ξ‖ ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hξ)]

lemma integral_norm_rpow_two_eq {f : ℂ → ℂ} :
    (∫ w, ‖f w‖ ^ (2 : ℝ)) = ∫ w, ‖f w‖ ^ 2 := by
  simp_rw [Real.rpow_two]

/-- Plancherel for `C_c^∞`: `∫ |𝓕f|² = ∫ |f|²`. -/
lemma integral_norm_sq_fourier_of_smooth {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) : (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ w, ‖f w‖ ^ 2 := by
  let s : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  let s' : SchwartzMap ℂ ℂ := 𝓕 s
  have h := SchwartzMap.integral_norm_sq_fourier s
  have heq : (⇑s' : ℂ → ℂ) = 𝓕 f := rfl
  have heq' : (⇑s : ℂ → ℂ) = f := rfl
  rwa [heq, heq'] at h

lemma memLp_norm_fourier_two_of_smooth {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    MemLp (fun ξ => ‖𝓕 f ξ‖) (ENNReal.ofReal 2) volume := by
  let s : SchwartzMap ℂ ℂ := 𝓕 (hf_supp.toSchwartzMap hf_smooth)
  have h : MemLp (⇑s) (ENNReal.ofReal 2) volume := s.memLp _
  have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
  rw [heq] at h
  exact h.norm

/-- **The `L²` pairing bound.** For `f, g ∈ C_c^∞`, `|∫ Bf · conj g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem norm_integral_beurlingTransform_mul_conj_le_two {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ z, beurlingTransform f z * conj (g z)‖ ≤
      1 * (∫ w, ‖f w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ w, ‖g w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [integral_beurlingTransform_mul_conj hf_smooth.continuous
    (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp)
    (integrable_fourier_of_smooth hf_supp hf_smooth)
    (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp), one_mul,
    integral_norm_rpow_two_eq, integral_norm_rpow_two_eq,
    ← integral_norm_sq_fourier_of_smooth hf_supp hf_smooth,
    ← integral_norm_sq_fourier_of_smooth hg_supp hg_smooth]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hF := memLp_norm_fourier_two_of_smooth hf_supp hf_smooth
  have hG := memLp_norm_fourier_two_of_smooth hg_supp hg_smooth
  have hint : Integrable (fun ξ => ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖) := by
    have := Real.HolderConjugate.two_two.ennrealOfReal
    exact hF.integrable_mul (q := ENNReal.ofReal 2) hG
  calc (∫ ξ, ‖conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)‖)
      ≤ ∫ ξ, ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
          (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have := norm_conj_div_le_one ξ
        have h0 : 0 ≤ ‖𝓕 f ξ‖ * ‖𝓕 g ξ‖ := by positivity
        nlinarith [norm_nonneg (𝓕 f ξ), norm_nonneg (𝓕 g ξ)]
    _ ≤ (∫ ξ, ‖𝓕 f ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ ξ, ‖𝓕 g ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ => norm_nonneg _) hF hG
    _ = _ := by rw [integral_norm_rpow_two_eq, integral_norm_rpow_two_eq]

/-- **Smooth bound from a pairing bound.** For `p ≥ 2`, `q` its conjugate and `f ∈ C_c^∞`, a
pairing bound `|∫ Bf · conj g| ≤ C ‖f‖_p ‖g‖_q` against all `g ∈ C_c^∞` gives
`‖Bf‖_p ≤ C ‖f‖_p`. -/
theorem eLpNorm_beurlingTransform_le_of_pairing {p q C : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (hC : 0 ≤ C) {f : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hpair : ∀ g : ℂ → ℂ, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
      ‖∫ z, beurlingTransform f z * conj (g z)‖ ≤
        C * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q)) :
    eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hA : 0 ≤ C * (∫ w, ‖f w‖ ^ p) ^ (1 / p) :=
    mul_nonneg hC (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  have H := eLpNorm_le_of_forall_norm_integral_mul_conj_le (by linarith) hpq hA
    (continuous_beurlingTransform_of_smooth hf_supp hf_smooth) hpair
  rw [eLpNorm_eq_ofReal_integral (by linarith) hf_supp hf_smooth.continuous,
    ← ENNReal.ofReal_mul hC]
  exact H

/-- **`‖B‖₂ ≤ 1`.** `1` is an admissible `L²` bound constant for the Beurling–Ahlfors
transform. -/
theorem isBound_two_one : IsBound 2 1 :=
  isBound_of_smooth_bound (by norm_num) one_pos fun f hf_supp hf_smooth =>
    eLpNorm_beurlingTransform_le_of_pairing le_rfl Real.HolderConjugate.two_two zero_le_one
      hf_supp hf_smooth fun g hg_supp hg_smooth =>
        norm_integral_beurlingTransform_mul_conj_le_two hf_supp hf_smooth hg_supp hg_smooth

/-! ### `B` on step and simple functions -/

lemma indicator_const_eq_smul (A : Set ℂ) (c : ℂ) :
    A.indicator (fun _ => c) = c • A.indicator (1 : ℂ → ℂ) := by
  funext x
  by_cases hx : x ∈ A <;> simp [hx]

lemma memLp_stepFun {ι : Type*} {s : Finset ι} {A : ι → Set ℂ}
    (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, volume (A k) < ⊤) (c : ι → ℂ)
    (p : ℝ≥0∞) : MemLp (stepFun s c A) p volume := by
  have : stepFun s c A = ∑ k ∈ s, (A k).indicator (fun _ => c k) := by
    funext x; simp [stepFun, Finset.sum_apply]
  rw [this]
  exact memLp_finsetSum' s fun k hk =>
    memLp_indicator_const p (hAm k hk).nullMeasurableSet _ (Or.inr (hAf k hk).ne)

lemma beurlingTransform_zero_ae : beurlingTransform (0 : ℂ → ℂ) =ᵐ[volume] 0 := by
  have h := beurlingTransform_smul_ae (p := 2) one_lt_two
    (MemLp.zero : MemLp (0 : ℂ → ℂ) (ENNReal.ofReal 2) volume) 0
  simpa using h

/-- **`B` is almost everywhere linear on step functions** over sets of finite measure. -/
theorem beurlingTransform_stepFun_ae {ι : Type*} (s : Finset ι) {A : ι → Set ℂ}
    (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, volume (A k) < ⊤) (c : ι → ℂ) :
    beurlingTransform (stepFun s c A) =ᵐ[volume]
      fun z => ∑ k ∈ s, c k * beurlingTransform ((A k).indicator 1) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : stepFun (∅ : Finset ι) c A = 0 := by funext x; simp [stepFun]
    rw [this]
    filter_upwards [beurlingTransform_zero_ae] with z hz
    simp [hz]
  | insert j s hj ih =>
    have hAm' : ∀ k ∈ s, MeasurableSet (A k) := fun k hk => hAm k (Finset.mem_insert_of_mem hk)
    have hAf' : ∀ k ∈ s, volume (A k) < ⊤ := fun k hk => hAf k (Finset.mem_insert_of_mem hk)
    have hAj : MeasurableSet (A j) := hAm j (Finset.mem_insert_self j s)
    have hAfj : volume (A j) < ⊤ := hAf j (Finset.mem_insert_self j s)
    have hsplit : stepFun (insert j s) c A = (A j).indicator (fun _ => c j) + stepFun s c A := by
      funext x; simp [stepFun, Finset.sum_insert hj]
    have hind : MemLp ((A j).indicator (1 : ℂ → ℂ)) (ENNReal.ofReal 2) volume :=
      memLp_indicator_const _ hAj.nullMeasurableSet 1 (Or.inr hAfj.ne)
    have hindc : MemLp ((A j).indicator (fun _ => c j)) (ENNReal.ofReal 2) volume :=
      memLp_indicator_const _ hAj.nullMeasurableSet _ (Or.inr hAfj.ne)
    rw [hsplit]
    filter_upwards [beurlingTransform_add_ae one_lt_two hindc (memLp_stepFun hAm' hAf' c _),
      beurlingTransform_smul_ae one_lt_two hind (c j), ih hAm' hAf'] with z h1 h2 h3
    rw [h1, Pi.add_apply, indicator_const_eq_smul, h2, Pi.smul_apply, h3, Finset.sum_insert hj,
      smul_eq_mul]

lemma pairwiseDisjoint_preimage_singleton (φ : SimpleFunc ℂ ℂ) (s : Finset ℂ) :
    (s : Set ℂ).PairwiseDisjoint (fun c => (φ : ℂ → ℂ) ⁻¹' {c}) := by
  intro c _ d _ hcd
  refine Set.disjoint_left.mpr fun x hc hd => hcd ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hc hd
  exact hc.symm.trans hd

/-- A simple function is the step function over the preimages of its nonzero values. -/
lemma simpleFunc_eq_stepFun (φ : SimpleFunc ℂ ℂ) :
    (φ : ℂ → ℂ) = stepFun (φ.range.filter (· ≠ 0)) id (fun c => (φ : ℂ → ℂ) ⁻¹' {c}) := by
  funext x
  by_cases hx : φ x = 0
  · rw [hx, stepFun_eq_zero]
    intro k hk
    simp only [Finset.mem_filter] at hk
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hx]
    exact fun h => hk.2 h.symm
  · rw [stepFun_eq_of_mem (pairwiseDisjoint_preimage_singleton φ _) id
      (j := φ x) (by simp [hx]) (by simp)]
    rfl

/-- **Riesz–Thorin for `B` on simple functions.** For `r ≥ 2`, `0 < θ < 1`,
`1/p = (1-θ)/2 + θ/r`, `q` the conjugate exponent and simple `φ, ψ ∈ L²`,
`|∫ Bφ · ψ| ≤ √(2r(r-1))^θ ‖φ‖_p ‖ψ‖_q`. -/
theorem norm_integral_beurlingTransform_simple_le {r p q θ : ℝ} (hr : 2 ≤ r) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hp : 1 / p = (1 - θ) / 2 + θ / r) (hpq : p.HolderConjugate q)
    (φ ψ : SimpleFunc ℂ ℂ) (hφ : MemLp φ (ENNReal.ofReal 2) volume)
    (hψ : MemLp ψ (ENNReal.ofReal 2) volume) :
    ‖∫ z, beurlingTransform φ z * ψ z‖ ≤
      Real.sqrt (2 * r * (r - 1)) ^ θ * (eLpNorm φ (ENNReal.ofReal p) volume).toReal *
        (eLpNorm ψ (ENNReal.ofReal q) volume).toReal := by
  have h2 : ENNReal.ofReal 2 ≠ 0 := by simp
  have hAm : ∀ k ∈ φ.range.filter (· ≠ 0), MeasurableSet ((φ : ℂ → ℂ) ⁻¹' {k}) :=
    fun k _ => φ.measurableSet_preimage _
  have hAf : ∀ k ∈ φ.range.filter (· ≠ 0), volume ((φ : ℂ → ℂ) ⁻¹' {k}) < ⊤ := fun k hk =>
    SimpleFunc.measure_preimage_lt_top_of_memLp h2 ENNReal.ofReal_ne_top φ hφ k
      (Finset.mem_filter.mp hk).2
  have hBm : ∀ k ∈ ψ.range.filter (· ≠ 0), MeasurableSet ((ψ : ℂ → ℂ) ⁻¹' {k}) :=
    fun k _ => ψ.measurableSet_preimage _
  have hBf : ∀ k ∈ ψ.range.filter (· ≠ 0), volume ((ψ : ℂ → ℂ) ⁻¹' {k}) < ⊤ := fun k hk =>
    SimpleFunc.measure_preimage_lt_top_of_memLp h2 ENNReal.ofReal_ne_top ψ hψ k
      (Finset.mem_filter.mp hk).2
  have H := norm_integral_mul_le_interp (μ := volume) beurlingTransform (r := r)
    (M₀ := 1) (M₁ := Real.sqrt (2 * r * (r - 1))) (by linarith) hθ0 hθ1 zero_le_one
    (Real.sqrt_nonneg _) hp hpq (fun f hf => isBound_two_one f hf)
    (fun f hf => isBound_sqrt_two_mul_mul_sub_one hr f hf) hAm hAf
    (pairwiseDisjoint_preimage_singleton φ _) hBm hBf (pairwiseDisjoint_preimage_singleton ψ _)
    (beurlingTransform_stepFun_ae _ hAm hAf) id id
  rw [← simpleFunc_eq_stepFun, ← simpleFunc_eq_stepFun, Real.one_rpow, one_mul] at H
  exact H

/-! ### Passing to `C_c^∞` by simple-function approximation -/

/-- The simple approximations `SimpleFunc.approxOn f univ 0`. -/
def approx {f : ℂ → ℂ} (hf : Measurable f) (n : ℕ) : SimpleFunc ℂ ℂ :=
  SimpleFunc.approxOn f hf univ 0 (mem_univ 0) n

lemma memLp_approx {f : ℂ → ℂ} (hf : Measurable f) {p : ℝ≥0∞} (hfp : MemLp f p volume)
    (n : ℕ) : MemLp (approx hf n) p volume :=
  SimpleFunc.memLp_approxOn hf hfp (mem_univ 0)
    (MemLp.zero : MemLp (0 : ℂ → ℂ) p volume) n

lemma tendsto_eLpNorm_approx_sub {f : ℂ → ℂ} (hf : Measurable f) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hfp : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (⇑(approx hf n) - f) p volume) atTop (𝓝 0) :=
  SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf (mem_univ 0) hp (by simp)
    (by simpa using hfp.eLpNorm_lt_top)

lemma tendsto_toReal_eLpNorm {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hu : ∀ n, MemLp (u n) p volume) (hf : MemLp f p volume)
    (h : Tendsto (fun n => eLpNorm (u n - f) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (u n) p volume).toReal) atTop
      (𝓝 (eLpNorm f p volume).toReal) := by
  have hL : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact h.congr fun n => (eLpNorm_congr_ae ((hu n).coeFn_toLp.sub hf.coeFn_toLp)).symm
  have := (continuous_norm.tendsto _).comp hL
  simpa [Function.comp_def, Lp.norm_toLp] using this

/-- **Continuity of the `B`-pairing in `L² × L²`.** -/
lemma tendsto_integral_beurlingTransform_mul {u v : ℕ → ℂ → ℂ} {f h : ℂ → ℂ}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal 2) volume)
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal 2) volume)
    (hf : MemLp f (ENNReal.ofReal 2) volume) (hh : MemLp h (ENNReal.ofReal 2) volume)
    (hu_t : Tendsto (fun n => eLpNorm (u n - f) (ENNReal.ofReal 2) volume) atTop (𝓝 0))
    (hv_t : Tendsto (fun n => eLpNorm (v n - h) (ENNReal.ofReal 2) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, beurlingTransform (u n) z * v n z) atTop
      (𝓝 (∫ z, beurlingTransform f z * h z)) := by
  have two := Real.HolderConjugate.two_two
  have := two.ennrealOfReal
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by simp
  -- `B` maps `L²` to `L²` with norm `≤ 1`
  have hB : ∀ g : ℂ → ℂ, MemLp g (ENNReal.ofReal 2) volume →
      eLpNorm (beurlingTransform g) (ENNReal.ofReal 2) volume ≤
        eLpNorm g (ENNReal.ofReal 2) volume := fun g hg => by
    simpa using isBound_two_one g hg.aestronglyMeasurable
  have hBmem : ∀ g : ℂ → ℂ, MemLp g (ENNReal.ofReal 2) volume →
      MemLp (beurlingTransform g) (ENNReal.ofReal 2) volume := fun g hg =>
    lt_of_le_of_lt (hB g hg) hg.eLpNorm_lt_top
  set E : ℕ → ℝ≥0∞ := fun n =>
    eLpNorm (u n - f) (ENNReal.ofReal 2) volume *
        (eLpNorm (v n - h) (ENNReal.ofReal 2) volume + eLpNorm h (ENNReal.ofReal 2) volume) +
      eLpNorm f (ENNReal.ofReal 2) volume * eLpNorm (v n - h) (ENNReal.ofReal 2) volume
  have hE : Tendsto E atTop (𝓝 0) := by
    have hh_ne : eLpNorm h (ENNReal.ofReal 2) volume ≠ ⊤ := hh.eLpNorm_ne_top
    have hf_ne : eLpNorm f (ENNReal.ofReal 2) volume ≠ ⊤ := hf.eLpNorm_ne_top
    have t1 := ENNReal.Tendsto.mul hu_t (Or.inr (by simpa using hh_ne))
      (hv_t.add tendsto_const_nhds) (Or.inr ENNReal.zero_ne_top)
    have t2 := ENNReal.Tendsto.const_mul hv_t (Or.inr hf_ne)
    simpa [E] using t1.add t2
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le)
    fun n => ?_
  -- the estimate
  have hBuf : beurlingTransform (u n) =ᵐ[volume]
      beurlingTransform (u n - f) + beurlingTransform f := by
    have := beurlingTransform_add_ae one_lt_two ((hu n).sub hf) hf
    simpa using this
  have hint1 : Integrable (fun z => beurlingTransform (u n - f) z * v n z) volume :=
    (hBmem _ ((hu n).sub hf)).integrable_mul (q := ENNReal.ofReal 2) (hv n)
  have hint2 : Integrable (fun z => beurlingTransform f z * v n z) volume :=
    (hBmem _ hf).integrable_mul (q := ENNReal.ofReal 2) (hv n)
  have hint3 : Integrable (fun z => beurlingTransform f z * h z) volume :=
    (hBmem _ hf).integrable_mul (q := ENNReal.ofReal 2) hh
  have hint4 : Integrable (fun z => beurlingTransform f z * (v n - h) z) volume :=
    (hBmem _ hf).integrable_mul (q := ENNReal.ofReal 2) ((hv n).sub hh)
  have hsplit : (∫ z, beurlingTransform (u n) z * v n z) - ∫ z, beurlingTransform f z * h z =
      (∫ z, beurlingTransform (u n - f) z * v n z) +
        ∫ z, beurlingTransform f z * (v n - h) z := by
    have hcongr : (fun z => beurlingTransform (u n) z * v n z) =ᵐ[volume]
        fun z => beurlingTransform (u n - f) z * v n z + beurlingTransform f z * v n z := by
      filter_upwards [hBuf] with z hz
      rw [hz, Pi.add_apply, add_mul]
    rw [integral_congr_ae hcongr]
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_add hint1 hint2, integral_sub hint2 hint3]
    ring
  rw [eDist_eq_eNorm_sub, hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (enorm_integral_mul_le two).trans ?_
    refine mul_le_mul' (hB _ ((hu n).sub hf)) ?_
    calc eLpNorm (v n) (ENNReal.ofReal 2) volume
        = eLpNorm ((v n - h) + h) (ENNReal.ofReal 2) volume := by simp
      _ ≤ _ := eLpNorm_add_le h1
  · exact (enorm_integral_mul_le two).trans (by gcongr; exact hB _ hf)

lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

/-- **Riesz–Thorin pairing bound for `B` on `C_c^∞`.** For `r ≥ 2`, `0 < θ < 1`,
`1/p = (1-θ)/2 + θ/r`, `q` the conjugate exponent and `f, g ∈ C_c^∞(ℂ, ℂ)`,
`|∫ Bf · conj g| ≤ √(2r(r-1))^θ ‖f‖_p ‖g‖_q`. -/
theorem norm_integral_beurlingTransform_mul_conj_le_interp {r p q θ : ℝ} (hr : 2 ≤ r)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 / p = (1 - θ) / 2 + θ / r)
    (hpq : p.HolderConjugate q) {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ z, beurlingTransform f z * conj (g z)‖ ≤
      Real.sqrt (2 * r * (r - 1)) ^ θ * (∫ w, ‖f w‖ ^ p) ^ (1 / p) *
        (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have := fact_one_le_ofReal hpq.lt.le
  have := fact_one_le_ofReal hpq.symm.lt.le
  have hfc : Continuous f := hf_smooth.continuous
  set h : ℂ → ℂ := fun z => conj (g z) with hh_def
  have hhc : Continuous h := Complex.continuous_conj.comp hg_smooth.continuous
  have hh_supp : HasCompactSupport h := hg_supp.comp_left (by simp)
  have hfm := hfc.measurable
  have hhm := hhc.measurable
  have hf2 : MemLp f (ENNReal.ofReal 2) volume := hfc.memLp_of_hasCompactSupport hf_supp
  have hh2 : MemLp h (ENNReal.ofReal 2) volume := hhc.memLp_of_hasCompactSupport hh_supp
  have hfp : MemLp f (ENNReal.ofReal p) volume := hfc.memLp_of_hasCompactSupport hf_supp
  have hhq : MemLp h (ENNReal.ofReal q) volume := hhc.memLp_of_hasCompactSupport hh_supp
  have hlim := tendsto_integral_beurlingTransform_mul
    (fun n => memLp_approx hfm hf2 n) (fun n => memLp_approx hhm hh2 n) hf2 hh2
    (tendsto_eLpNorm_approx_sub hfm ENNReal.ofReal_ne_top hf2)
    (tendsto_eLpNorm_approx_sub hhm ENNReal.ofReal_ne_top hh2)
  have hnf := tendsto_toReal_eLpNorm (fun n => memLp_approx hfm hfp n) hfp
    (tendsto_eLpNorm_approx_sub hfm ENNReal.ofReal_ne_top hfp)
  have hnh := tendsto_toReal_eLpNorm (fun n => memLp_approx hhm hhq n) hhq
    (tendsto_eLpNorm_approx_sub hhm ENNReal.ofReal_ne_top hhq)
  have hle := le_of_tendsto_of_tendsto' hlim.norm
    ((hnf.const_mul (Real.sqrt (2 * r * (r - 1)) ^ θ)).mul hnh)
    fun n => norm_integral_beurlingTransform_simple_le hr hθ0 hθ1 hp hpq _ _
      (memLp_approx hfm hf2 n) (memLp_approx hhm hh2 n)
  have ef : (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ w, ‖f w‖ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_ofReal_integral hp0 hf_supp hfc, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  have eh : (eLpNorm h (ENNReal.ofReal q) volume).toReal = (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
    rw [eLpNorm_eq_ofReal_integral hq0 hh_supp hhc, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    simp [hh_def]
  rw [ef, eh] at hle
  exact hle

/-- **Riesz–Thorin for the Beurling–Ahlfors transform.** For `r ≥ 2`, `0 < θ < 1` and
`1/p = (1-θ)/2 + θ/r`, `√(2r(r-1))^θ` is an admissible `L^p` bound constant for `B`
(interpolating `‖B‖₂ ≤ 1` and `‖B‖_r ≤ √(2r(r-1))`). -/
theorem isBound_interp {r p θ : ℝ} (hr : 2 ≤ r) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 / p = (1 - θ) / 2 + θ / r) :
    IsBound p (Real.sqrt (2 * r * (r - 1)) ^ θ) := by
  have hr0 : 0 < r := by linarith
  have hinv_pos : 0 < 1 / p := by rw [hp]; positivity
  have hp0 : 0 < p := by simpa using hinv_pos
  have hp2 : 2 ≤ p := by
    have h1 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left hθ0.le two_pos hr
    have h2 : 1 / p ≤ 1 / 2 := by rw [hp]; linarith
    rwa [one_div_le_one_div hp0 two_pos] at h2
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
  have hC : 0 < Real.sqrt (2 * r * (r - 1)) ^ θ :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by nlinarith)) _
  exact isBound_of_smooth_bound (by linarith) hC fun f hf_supp hf_smooth =>
    eLpNorm_beurlingTransform_le_of_pairing hp2 hpq hC.le hf_supp hf_smooth
      fun g hg_supp hg_smooth => norm_integral_beurlingTransform_mul_conj_le_interp hr hθ0 hθ1 hp
        hpq hf_supp hf_smooth hg_supp hg_smooth

/-! ### The exact certificate `(99/2)^{11(p-2)/(14p)} ≤ 1.575 (p - 1)` on `[2, 11/2]`

On each interval `[a, b]` the exponent `e(p) = 11(p-2)/(14p)` (concave) lies below the chord
through rational values `e_a, e_b` (a convex quadratic in `p` with negative discriminant, checked
by `nlinarith`), so `(99/2)^{e(p)}` is below the weighted geometric mean of `(99/2)^{e_a}` and
`(99/2)^{e_b}`; these are below `1.575 (a - 1)` and `1.575 (b - 1)` by exact rational power
comparisons, and AM–GM finishes. The worst margin is near `p ≈ 4.87`, where the constant is
`1.57383`. -/

/-- `x^{m/n} ≤ y` from the exact comparison `x^m ≤ y^n`. -/
lemma rpow_le_of_pow_le {x y e : ℝ} (m n : ℕ) (hn : 0 < n) (he : e = m / n) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : x ^ m ≤ y ^ n) : x ^ e ≤ y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [he, div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  calc (x ^ m) ^ (n : ℝ)⁻¹ ≤ (y ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hx m) h (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = y := Real.pow_rpow_inv_natCast hy hn.ne'

/-- One certificate interval: chord bound on the exponent, endpoint comparisons, AM–GM. -/
lemma interval_cert {a b ea eb : ℝ} (hab : a < b) (ha : 1 ≤ a)
    (hea : (99 / 2 : ℝ) ^ ea ≤ 63 / 40 * (a - 1)) (heb : (99 / 2 : ℝ) ^ eb ≤ 63 / 40 * (b - 1))
    (hlin : ∀ q ∈ Icc a b, 11 * (q - 2) / (14 * q) ≤ ea + (eb - ea) * ((q - a) / (b - a)))
    {p : ℝ} (hp : p ∈ Icc a b) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) := by
  set t := (p - a) / (b - a) with ht
  have hba : 0 < b - a := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hp.1]) hba.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hba]; linarith [hp.2]
  have hX : (1 : ℝ) ≤ 99 / 2 := by norm_num
  have hX0 : (0 : ℝ) ≤ 99 / 2 := by norm_num
  calc (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ (99 / 2 : ℝ) ^ (ea + (eb - ea) * t) :=
        Real.rpow_le_rpow_of_exponent_le hX (hlin p hp)
    _ = ((99 / 2 : ℝ) ^ ea) ^ (1 - t) * ((99 / 2 : ℝ) ^ eb) ^ t := by
        rw [← Real.rpow_mul hX0, ← Real.rpow_mul hX0, ← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ (63 / 40 * (a - 1)) ^ (1 - t) * (63 / 40 * (b - 1)) ^ t := by
        gcongr
    _ ≤ (1 - t) * (63 / 40 * (a - 1)) + t * (63 / 40 * (b - 1)) :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0 (by nlinarith) (by nlinarith)
          (by ring)
    _ = 63 / 40 * (p - 1) := by
        rw [ht]
        field_simp
        ring

set_option exponentiation.threshold 400 in
/-- Certificate interval 1: `[2, 5/2]`, exponents `1/12`, `1/5`. -/
lemma cert_1 {p : ℝ} (hp : p ∈ Icc (2 : ℝ) (5 / 2 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (1 / 12 : ℝ)) (eb := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 1 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 1 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (491 / 196 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 2: `[5/2, 3]`, exponents `1/5`, `3/11`. -/
lemma cert_2 {p : ℝ} (hp : p ∈ Icc (5 / 2 : ℝ) (3 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (1 / 5 : ℝ)) (eb := (3 / 11 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 1 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 3 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (731 / 224 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 3: `[3, 7/2]`, exponents `3/11`, `9/26`. -/
lemma cert_3 {p : ℝ} (hp : p ∈ Icc (3 : ℝ) (7 / 2 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (3 / 11 : ℝ)) (eb := (9 / 26 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 3 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 9 26 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (1909 / 588 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 4: `[7/2, 4]`, exponents `9/26`, `15/38`. -/
lemma cert_4 {p : ℝ} (hp : p ∈ Icc (7 / 2 : ℝ) (4 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (9 / 26 : ℝ)) (eb := (15 / 38 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 9 26 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 15 38 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (337 / 84 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 5: `[4, 17/4]`, exponents `13/33`, `5/12`. -/
lemma cert_5 {p : ℝ} (hp : p ∈ Icc (4 : ℝ) (17 / 4 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (13 / 33 : ℝ)) (eb := (5 / 12 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 13 33 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 5 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (349 / 84 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 6: `[17/4, 9/2]`, exponents `5/12`, `45/103`. -/
lemma cert_6 {p : ℝ} (hp : p ∈ Icc (17 / 4 : ℝ) (9 / 2 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (5 / 12 : ℝ)) (eb := (45 / 103 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 5 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 45 103 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (771 / 175 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 7: `[9/2, 37/8]`, exponents `31/71`, `29/65`. -/
lemma cert_7 {p : ℝ} (hp : p ∈ Icc (9 / 2 : ℝ) (37 / 8 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (31 / 71 : ℝ)) (eb := (29 / 65 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 31 71 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 29 65 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (44731 / 9856 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 8: `[37/8, 19/4]`, exponents `29/65`, `76/167`. -/
lemma cert_8 {p : ℝ} (hp : p ∈ Icc (37 / 8 : ℝ) (19 / 4 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (29 / 65 : ℝ)) (eb := (76 / 167 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 29 65 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 76 167 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (101849 / 21728 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 9: `[19/4, 39/8]`, exponents `76/167`, `108/233`. -/
lemma cert_9 {p : ℝ} (hp : p ∈ Icc (19 / 4 : ℝ) (39 / 8 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (76 / 167 : ℝ)) (eb := (108 / 233 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 76 167 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 108 233 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (354605 / 73472 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 10: `[39/8, 5]`, exponents `127/274`, `58/123`. -/
lemma cert_10 {p : ℝ} (hp : p ∈ Icc (39 / 8 : ℝ) (5 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (127 / 274 : ℝ)) (eb := (58 / 123 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 127 274 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 58 123 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (149997 / 30352 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 11: `[5, 41/8]`, exponents `58/123`, `23/48`. -/
lemma cert_11 {p : ℝ} (hp : p ∈ Icc (5 : ℝ) (41 / 8 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (58 / 123 : ℝ)) (eb := (23 / 48 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 58 123 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 23 48 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (533 / 105 : ℝ)), hq.1, hq.2])
    hp

set_option exponentiation.threshold 400 in
/-- Certificate interval 12: `[41/8, 11/2]`, exponents `82/171`, `176/351`. -/
lemma cert_12 {p : ℝ} (hp : p ∈ Icc (41 / 8 : ℝ) (11 / 2 : ℝ)) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 63 / 40 * (p - 1) :=
  interval_cert (ea := (82 / 171 : ℝ)) (eb := (176 / 351 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 82 171 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 176 351 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 14 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]
      ring_nf
      nlinarith [sq_nonneg (q - (169565 / 32704 : ℝ)), hq.1, hq.2])
    hp

/-- **The exact certificate for the constant `1.575`.** For `2 ≤ p ≤ 11/2`,
`(99/2)^{11(p-2)/(14p)} ≤ 1.575 (p - 1)` (twelve intervals, each closed by an exact rational
power comparison). -/
theorem rpow_interp_le {p : ℝ} (hp2 : 2 ≤ p) (hp : p ≤ 11 / 2) :
    (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) ≤ 1575 / 1000 * (p - 1) := by
  rw [show (1575 / 1000 : ℝ) = 63 / 40 by norm_num]
  rcases le_or_gt p (5 / 2 : ℝ) with h1 | h1
  · exact cert_1 ⟨by linarith, h1⟩
  rcases le_or_gt p (3 : ℝ) with h2 | h2
  · exact cert_2 ⟨by linarith, h2⟩
  rcases le_or_gt p (7 / 2 : ℝ) with h3 | h3
  · exact cert_3 ⟨by linarith, h3⟩
  rcases le_or_gt p (4 : ℝ) with h4 | h4
  · exact cert_4 ⟨by linarith, h4⟩
  rcases le_or_gt p (17 / 4 : ℝ) with h5 | h5
  · exact cert_5 ⟨by linarith, h5⟩
  rcases le_or_gt p (9 / 2 : ℝ) with h6 | h6
  · exact cert_6 ⟨by linarith, h6⟩
  rcases le_or_gt p (37 / 8 : ℝ) with h7 | h7
  · exact cert_7 ⟨by linarith, h7⟩
  rcases le_or_gt p (19 / 4 : ℝ) with h8 | h8
  · exact cert_8 ⟨by linarith, h8⟩
  rcases le_or_gt p (39 / 8 : ℝ) with h9 | h9
  · exact cert_9 ⟨by linarith, h9⟩
  rcases le_or_gt p (5 : ℝ) with h10 | h10
  · exact cert_10 ⟨by linarith, h10⟩
  rcases le_or_gt p (41 / 8 : ℝ) with h11 | h11
  · exact cert_11 ⟨by linarith, h11⟩
  exact cert_12 ⟨by linarith, hp⟩

/-! ### The Bañuelos–Janakiraman bound -/

lemma pstar_eq_self {p : ℝ} (hp : 2 ≤ p) : pstar p = p := by
  rw [pstar, max_eq_left]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Interpolated bound at `r = 11/2`.** For `2 < p < 11/2`,
`(99/2)^{11(p-2)/(14p)}` is an admissible `L^p` bound constant for `B`. -/
theorem isBound_rpow_interp {p : ℝ} (hp2 : 2 < p) (hp : p < 11 / 2) :
    IsBound p ((99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p))) := by
  have hp0 : 0 < p := by linarith
  set θ := 11 * (p - 2) / (7 * p) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hpθ : 1 / p = (1 - θ) / 2 + θ / (11 / 2) := by rw [hθ]; field_simp; ring
  have H := isBound_interp (r := 11 / 2) (by norm_num) hθ0 hθ1 hpθ
  have hC : Real.sqrt (2 * (11 / 2) * (11 / 2 - 1)) ^ θ =
      (99 / 2 : ℝ) ^ (11 * (p - 2) / (14 * p)) := by
    rw [show (2 * (11 / 2) * (11 / 2 - 1) : ℝ) = 99 / 2 by norm_num,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [hθ]
    field_simp
    ring
  rwa [hC] at H

/-- **Bañuelos–Janakiraman (2008) for `p ≥ 2`, `IsBound` form.** For every `p ≥ 2`,
`1.575 (p* - 1)` is an admissible `L^p` bound constant for the Beurling–Ahlfors transform:
`‖Bf‖_p ≤ 1.575 (p* - 1) ‖f‖_p` for every almost everywhere strongly measurable `f : ℂ → ℂ`. -/
theorem isBound_banuelosJanakiraman_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    IsBound p ((1575 / 1000 : ℝ) * (pstar p - 1)) := by
  rw [pstar_eq_self hp]
  rcases hp.eq_or_lt with rfl | hp2
  · exact isBound_two_one.mono (by norm_num)
  rcases lt_or_ge p (11 / 2) with hp5 | hp5
  · exact (isBound_rpow_interp hp2 hp5).mono (rpow_interp_le hp hp5.le)
  · refine (isBound_sqrt_two_mul_mul_sub_one hp).mono ?_
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- **Bañuelos–Janakiraman (2008) for `p ≥ 2`.** `‖B‖_p ≤ 1.575 (p* - 1)` for every `p ≥ 2`. -/
theorem beurlingNorm_le_banuelosJanakiraman_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    beurlingNorm p ≤ (1575 / 1000 : ℝ) * (pstar p - 1) :=
  beurlingNorm_le_of_isBound (by linarith [two_le_pstar (show (1 : ℝ) < p by linarith)])
    (isBound_banuelosJanakiraman_of_two_le hp)

/-- **Bañuelos–Janakiraman for `p ≥ 2`, board form.** For every `p ≥ 2`, `1.575 (p - 1)` is an
admissible `L^p` bound constant for the Beurling–Ahlfors transform. -/
theorem isBound_banuelosJanakiraman_ge_two :
    ∀ p : ℝ, 2 ≤ p → IsBound p ((1575 / 1000) * (p - 1)) := fun p hp => by
  simpa [pstar_eq_self hp] using isBound_banuelosJanakiraman_of_two_le hp

end MathlibExt.Analysis.BeurlingAhlforsInterpolation
