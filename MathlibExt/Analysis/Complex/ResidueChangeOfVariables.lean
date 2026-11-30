/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Residue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.LinearCombination

/-!
# Invariance of the residue under a holomorphic change of variables

Let `f` be holomorphic on a punctured neighbourhood of `z₀`, with an arbitrary isolated singularity
at `z₀` (a pole or an essential singularity), and let `φ` be holomorphic near `w₀` with
`φ w₀ = z₀` and `φ' w₀ ≠ 0`. Then
`Res_{w = w₀} f(φ(w)) φ'(w) = Res_{z = z₀} f(z)` (`Complex.residue_comp_mul_deriv`, with a version
for `φ` analytic at `w₀`, `Complex.residue_comp_mul_deriv_of_analyticAt`). In the language of
Riemann surfaces, the residue of a holomorphic `1`-form `f(z) dz` at an isolated singularity does
not depend on the local coordinate.

The residue is ATLAS's `Complex.residue`, the normalized integral `(2πi)⁻¹ ∮ f` over small circles;
after a translation to `w₀ = φ w₀ = 0`, both sides are computed as such integrals.

The file also proves basic properties of `Complex.residue` for functions holomorphic on a punctured
neighbourhood: additivity and linearity (`Complex.residue_add`, `Complex.residue_sub`,
`Complex.residue_smul`, `Complex.residue_const_mul`), the residue `1` of `(z - a)⁻¹` at `a`
(`Complex.residue_sub_inv`), the vanishing of the residue of a function holomorphic at the point
(`Complex.residue_eq_zero_of_eventually_differentiableAt`), and invariance under translation
(`Complex.residue_comp_add_const`).

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS Graduate Studies in Mathematics 5,
  1995, Chapter IV, Corollary 3.13 (the residue of a meromorphic `1`-form does not depend on the
  chart), here in local coordinates and for essential singularities as well.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### Normalized circle integrals and the decomposition on an annulus -/

/-- The normalized circle integral `(2πi)⁻¹ ∮_{|z-c|=ρ} g(z) dz`, used for bookkeeping in the
proofs below; when `g` is holomorphic on a punctured disc about `c` and `ρ` is smaller than its
radius, it is the residue `Complex.residue g c`. -/
private noncomputable def normCircleIntegral (g : ℂ → ℂ) (c : ℂ)
    (ρ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * circleIntegral g c ρ

omit [CompleteSpace E] in
/-- A function differentiable on the punctured disc `0 < |z - c| < R` is integrable on every
circle about `c` of radius `ρ ∈ (0, R)`. -/
private theorem circleIntegrable_of_punctured
    {g : ℂ → E} {c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : ∀ z : ℂ, z ≠ c → dist z c < R → DifferentiableAt ℂ g z) :
    CircleIntegrable g c ρ := by
  apply ContinuousOn.circleIntegrable hρ.le
  intro z hz
  have hzρ : dist z c = ρ := Metric.mem_sphere.mp hz
  have hzne : z ≠ c := by
    intro hzc
    rw [hzc, dist_self] at hzρ
    exact hρ.ne' hzρ.symm
  exact (hg z hzne (by rw [hzρ]; exact hρR)).continuousAt.continuousWithinAt

/-- Cauchy's theorem on an annulus, for a function differentiable on a punctured disc. -/
private theorem circleIntegral_eq_of_punctured_of_le
    {g : ℂ → ℂ} {c : ℂ} {R ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂R : ρ₂ < R) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hg : ∀ z : ℂ, z ≠ c → dist z c < R → DifferentiableAt ℂ g z) :
    circleIntegral g c ρ₂ = circleIntegral g c ρ₁ := by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hρ₁ hρ₁₂ (s := (∅ : Set ℂ)) Set.countable_empty
  · -- continuity on the closed annulus
    intro z hz
    obtain ⟨hz₂, hz₁⟩ := hz
    have hz₁' : ρ₁ ≤ dist z c :=
      le_of_not_gt (fun hlt => hz₁ (Metric.mem_ball.mpr hlt))
    have hzne : z ≠ c := by
      have hpos : 0 < dist z c := lt_of_lt_of_le hρ₁ hz₁'
      intro hzc
      rw [hzc, dist_self] at hpos
      exact lt_irrefl 0 hpos
    have hzlt : dist z c < R :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz₂) hρ₂R
    exact (hg z hzne hzlt).continuousAt.continuousWithinAt
  · -- differentiability on the open annulus
    intro z hz
    obtain ⟨hz₂, hz₁⟩ := hz.1
    have hz₁' : ρ₁ < dist z c :=
      lt_of_not_ge (fun hle => hz₁ (Metric.mem_closedBall.mpr hle))
    have hzne : z ≠ c := by
      have hpos : 0 < dist z c := lt_trans hρ₁ hz₁'
      intro hzc
      rw [hzc, dist_self] at hpos
      exact lt_irrefl 0 hpos
    exact hg z hzne (lt_trans (Metric.mem_ball.mp hz₂) hρ₂R)

/-- For a function differentiable on the punctured disc `0 < |z - c| < R`, the normalized circle
integral does not depend on the radius in `(0, R)`. -/
private theorem normCircleIntegral_eq_of_punctured
    {g : ℂ → ℂ} {c : ℂ} {R ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁R : ρ₁ < R) (hρ₂ : 0 < ρ₂) (hρ₂R : ρ₂ < R)
    (hg : ∀ z : ℂ, z ≠ c → dist z c < R → DifferentiableAt ℂ g z) :
    normCircleIntegral g c ρ₁ = normCircleIntegral g c ρ₂ := by
  unfold normCircleIntegral
  rcases le_total ρ₁ ρ₂ with hle | hle
  · rw [circleIntegral_eq_of_punctured_of_le
      hρ₁ hρ₂R hle hg]
  · rw [circleIntegral_eq_of_punctured_of_le
      hρ₂ hρ₁R hle hg]

/-- Cauchy's theorem on a disc, for the normalized circle integral. -/
private theorem normCircleIntegral_eq_zero_of_ball
    {g : ℂ → ℂ} {c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : ∀ z : ℂ, dist z c < R → DifferentiableAt ℂ g z) :
    normCircleIntegral g c ρ = 0 := by
  have hcirc : circleIntegral g c ρ = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hρ.le (s := (∅ : Set ℂ)) Set.countable_empty
    · intro z hz
      exact (hg z (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        hρR)).continuousAt.continuousWithinAt
    · intro z hz
      exact hg z (lt_trans (Metric.mem_ball.mp hz.1) hρR)
  unfold normCircleIntegral
  rw [hcirc, mul_zero]
/-- If `H` is holomorphic on `{z | r₁ < ‖z‖}` and tends to `0` at infinity, then on that region
`H z = b / z + B' z` for a constant `b` and a function `B` holomorphic there. -/
private theorem exists_eq_mul_inv_add_deriv {H : ℂ → ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hHdiff : DifferentiableOn ℂ H {z | r₁ < ‖z‖})
    (hHdecay : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖H z‖ < ε) :
    ∃ b : ℂ, ∃ B : ℂ → ℂ,
      (∀ z : ℂ, r₁ < ‖z‖ → H z = b * z⁻¹ + deriv B z) ∧
        ∀ z : ℂ, r₁ < ‖z‖ → DifferentiableAt ℂ B z := by
  classical
  -- `K u = H (1 / u)`, extended by `0` at `u = 0`
  set K : ℂ → ℂ := Function.update (fun u => H u⁻¹) 0 0 with hKdef
  have hK0 : K 0 = 0 := Function.update_self 0 0 _
  have hKne : ∀ u : ℂ, u ≠ 0 → K u = H u⁻¹ :=
    fun u hu => Function.update_of_ne hu 0 _
  have hKtend : Tendsto K (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    rw [← nhdsWithin_univ, Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    obtain ⟨R, hR⟩ := hHdecay ε hε
    refine ⟨(max R 0 + 1)⁻¹, by positivity, fun u hu hd => ⟨Set.mem_univ u, ?_⟩⟩
    have hu0 : u ≠ 0 := hu
    have hunorm : ‖u‖ < (max R 0 + 1)⁻¹ := by
      rwa [dist_eq_norm, sub_zero] at hd
    have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hinv : R < ‖u⁻¹‖ := by
      rw [norm_inv]
      have h1 : (max R 0 + 1) < ‖u‖⁻¹ := by
        have hanti := inv_strictAnti₀ hupos hunorm
        rwa [inv_inv] at hanti
      have h2 : R < max R 0 + 1 := by
        have := le_max_left R 0
        linarith
      exact lt_trans h2 h1
    rw [dist_eq_norm, sub_zero, hKne u hu0]
    exact hR u⁻¹ hinv
  -- the singularity of `K` at `0` is removable
  have hr₁inv : (0 : ℝ) < r₁⁻¹ := inv_pos.mpr hr₁
  have hslope : ∀ (f : ℂ → ℂ) (u : ℂ), u ≠ 0 →
      u * dslope f 0 u = f u - f 0 := by
    intro f u hu
    rw [dslope_of_ne f hu]
    simp [slope, smul_eq_mul, hu]
  have hKdiff : DifferentiableOn ℂ K (Metric.ball (0 : ℂ) r₁⁻¹) := by
    have hmem : Metric.ball (0 : ℂ) r₁⁻¹ ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁inv)
    have hdiffpunct : DifferentiableOn ℂ K
        (Metric.ball (0 : ℂ) r₁⁻¹ \ {(0 : ℂ)}) := by
      intro u hu
      have hu0 : u ≠ 0 := by
        have h := hu.2
        simpa using h
      have huball : u ∈ Metric.ball (0 : ℂ) r₁⁻¹ := hu.1
      have hunorm : ‖u‖ < r₁⁻¹ := by
        rwa [Metric.mem_ball, dist_eq_norm, sub_zero] at huball
      have hinvnorm : r₁ < ‖u⁻¹‖ := by
        rw [norm_inv]
        have hanti := inv_strictAnti₀ (norm_pos_iff.mpr hu0) hunorm
        rwa [inv_inv] at hanti
      have hHAt : DifferentiableAt ℂ H u⁻¹ :=
        (hHdiff u⁻¹ hinvnorm).differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hinvnorm)
      have hGuAt : DifferentiableAt ℂ (fun v => H v⁻¹) u :=
        hHAt.comp u (hasDerivAt_inv hu0).differentiableAt
      have heq : K =ᶠ[𝓝 u] (fun v => H v⁻¹) := by
        have hopen : ∀ᶠ v in 𝓝 u, v ≠ 0 :=
          (isOpen_compl_singleton.mem_nhds (by simpa using hu0))
        filter_upwards [hopen] with v hv
        exact hKne v hv
      exact (heq.differentiableAt_iff.mpr hGuAt).differentiableWithinAt
    have ho : (fun z => K z - K 0) =o[𝓝[≠] (0 : ℂ)]
        (fun z => (z - (0 : ℂ))⁻¹) := by
      rw [hK0]
      simp only [sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hevK : ∀ᶠ z in 𝓝[≠] (0 : ℂ), dist (K z) 0 < c :=
        hKtend.eventually (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hc))
      have hevball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
      filter_upwards [hevK, hevball, self_mem_nhdsWithin] with z hzK hzball hzNe
      have hz0 : z ≠ 0 := hzNe
      have hzK' : ‖K z‖ < c := by
        rwa [dist_eq_norm, sub_zero] at hzK
      have hznorm : ‖z‖ < 1 := by
        rwa [Metric.mem_ball, dist_eq_norm, sub_zero] at hzball
      have hinvge : (1 : ℝ) ≤ ‖z⁻¹‖ := by
        rw [norm_inv]
        have hanti := inv_anti₀ (norm_pos_iff.mpr hz0) hznorm.le
        simpa using hanti
      calc ‖K z‖ ≤ c := hzK'.le
        _ = c * 1 := (mul_one c).symm
        _ ≤ c * ‖z⁻¹‖ :=
            mul_le_mul_of_nonneg_left hinvge hc.le
    have hlim : (𝓝[≠] (0 : ℂ)).limUnder K = 0 := hKtend.limUnder_eq
    have hupd : Function.update K 0 ((𝓝[≠] (0 : ℂ)).limUnder K) = K := by
      rw [hlim]
      funext z
      by_cases hz : z = 0
      · rw [hz, Function.update_self, hK0]
      · exact Function.update_of_ne hz 0 K
    have h := Complex.differentiableOn_update_limUnder_of_isLittleO
      hmem hdiffpunct ho
    rwa [hupd] at h
  -- divide `K` twice by `u`
  set K₁ : ℂ → ℂ := dslope K 0 with hK₁def
  have hK₁diff : DifferentiableOn ℂ K₁ (Metric.ball (0 : ℂ) r₁⁻¹) := by
    have hmem : Metric.ball (0 : ℂ) r₁⁻¹ ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁inv)
    exact (Complex.differentiableOn_dslope hmem).mpr hKdiff
  set K₂ : ℂ → ℂ := dslope K₁ 0 with hK₂def
  have hK₂diff : DifferentiableOn ℂ K₂ (Metric.ball (0 : ℂ) r₁⁻¹) := by
    have hmem : Metric.ball (0 : ℂ) r₁⁻¹ ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁inv)
    exact (Complex.differentiableOn_dslope hmem).mpr hK₁diff
  obtain ⟨G, hGderiv'⟩ := hK₂diff.isExactOn_ball
  have hGdiff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r₁⁻¹) :=
    fun z hz => (hGderiv' z hz).differentiableAt.differentiableWithinAt
  have hGderiv : ∀ z ∈ Metric.ball (0 : ℂ) r₁⁻¹, deriv G z = K₂ z :=
    fun z hz => (hGderiv' z hz).deriv
  refine ⟨K₁ 0, fun z => - G (z⁻¹), fun z hz => ?_, fun z hz => ?_⟩
  · -- the identity `H z = b / z + B' z`
    have hz0' : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact (lt_trans hr₁ hz).false
    set u : ℂ := z⁻¹ with hudef
    have hu : u ∈ Metric.ball (0 : ℂ) r₁⁻¹ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, hudef, norm_inv]
      exact (inv_lt_inv₀ (norm_pos_iff.mpr hz0') hr₁).mpr hz
    have hGAt : DifferentiableAt ℂ G u :=
      (hGdiff u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    have hBhas : HasDerivAt (fun w => - G (w⁻¹))
        (-(deriv G u * (-(z ^ 2)⁻¹))) z :=
      ((hGAt.hasDerivAt).comp z (hasDerivAt_inv hz0')).neg
    have hderivB : deriv (fun w => - G (w⁻¹)) z = K₂ u * (z ^ 2)⁻¹ := by
      have h1 := hBhas.deriv
      rw [hGderiv u hu] at h1
      rw [h1]
      ring
    have hK₁u : K₁ u = K₁ 0 + u * K₂ u := by
      by_cases hu0 : u = 0
      · rw [hu0]
        simp
      · have h := hslope K₁ u hu0
        have hK₂u : K₂ u = dslope K₁ 0 u := rfl
        rw [← hK₂u] at h
        linear_combination -h
    have hKu : K u = u * K₁ u := by
      have hu0 : u ≠ 0 := by
        rw [hudef]
        exact inv_ne_zero hz0'
      have h := hslope K u hu0
      rw [hK0] at h
      have hds : u * K₁ u = u * dslope K 0 u := rfl
      rw [hds, h]
      simp
    have hHz : H z = K₁ 0 * z⁻¹ + K₂ u * (z ^ 2)⁻¹ := by
      have h1 : K u = H z := by
        rw [hudef, hKne _ (inv_ne_zero hz0'), inv_inv]
      rw [← h1, hKu, hK₁u, hudef, ← inv_pow]
      ring
    rw [hHz, hderivB]
  · -- `B` is differentiable
    have hz0' : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact (lt_trans hr₁ hz).false
    set u : ℂ := z⁻¹ with hudef
    have hu : u ∈ Metric.ball (0 : ℂ) r₁⁻¹ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, hudef, norm_inv]
      exact (inv_lt_inv₀ (norm_pos_iff.mpr hz0') hr₁).mpr hz
    have hGAt : DifferentiableAt ℂ G u :=
      (hGdiff u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    exact ((hGAt.comp z (hasDerivAt_inv hz0').differentiableAt)).neg


/-- If `T` is holomorphic on a disc about `0`, with `T 0 = 0` and `T' 0 ≠ 0`, then on a smaller
disc `T w = w * U w` with `U` holomorphic and nowhere zero (namely `U = dslope T 0`), and
`T' = U + w * U'`. -/
private theorem exists_eq_mul_slope {T : ℂ → ℂ} {S : ℝ}
    (hS : 0 < S) (hTdiff : DifferentiableOn ℂ T (Metric.ball (0 : ℂ) S))
    (hT0 : T 0 = 0) (hTder : deriv T 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ S ∧ ∃ U : ℂ → ℂ,
      DifferentiableOn ℂ U (Metric.ball (0 : ℂ) δ) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) δ, U w ≠ 0) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) δ, T w = w * U w) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) δ,
          deriv T w = U w + w * deriv U w := by
  classical
  set U : ℂ → ℂ := dslope T 0 with hUdef
  have hmemS : Metric.ball (0 : ℂ) S ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)
  have hUdiffS : DifferentiableOn ℂ U (Metric.ball (0 : ℂ) S) :=
    (Complex.differentiableOn_dslope hmemS).mpr hTdiff
  have hU0 : U 0 = deriv T 0 := dslope_same T 0
  have hUAt0 : DifferentiableAt ℂ U 0 :=
    (hUdiffS 0 (Metric.mem_ball_self hS)).differentiableAt hmemS
  have hUcont : ContinuousAt U 0 := hUAt0.continuousAt
  obtain ⟨δc, hδc, hδ⟩ := Metric.continuousAt_iff.mp hUcont ‖U 0‖
    (norm_pos_iff.mpr (by rw [hU0]; exact hTder))
  have hTw : ∀ w : ℂ, T w = w * U w := by
    intro w
    by_cases hw0 : w = 0
    · rw [hw0, hT0]
      simp
    · have h : w * dslope T 0 w = T w - T 0 := by
        rw [dslope_of_ne T hw0]
        simp [slope, smul_eq_mul, hw0]
      rw [hT0, sub_zero] at h
      have hUw : U w = dslope T 0 w := rfl
      rw [hUw]
      exact h.symm
  refine ⟨min δc S, lt_min hδc hS, min_le_right δc S, U,
    hUdiffS.mono (Metric.ball_subset_ball (min_le_right δc S)), ?_, ?_, ?_⟩
  · intro w hw
    have hwδ : dist w 0 < δc :=
      lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left δc S)
    have hdist := hδ hwδ
    intro hUw
    have hdist' : dist (U w) (U 0) = ‖U 0‖ := by
      rw [hUw]
      simp [dist_eq_norm]
    rw [hdist'] at hdist
    exact lt_irrefl _ hdist
  · intro w _hw
    exact hTw w
  · intro w hw
    have hwS : w ∈ Metric.ball (0 : ℂ) S :=
      Metric.ball_subset_ball (min_le_right δc S) hw
    have hUAt : DifferentiableAt ℂ U w :=
      (hUdiffS w hwS).differentiableAt (Metric.isOpen_ball.mem_nhds hwS)
    have heq : T =ᶠ[𝓝 w] (fun y => y * U y) :=
      Filter.Eventually.of_forall hTw
    have hderiv : deriv (fun y => y * U y) w =
        U w + w * deriv U w := by
      have hhas : HasDerivAt (fun y => y * U y)
          (1 * U w + w * deriv U w) w :=
        (hasDerivAt_id w).mul hUAt.hasDerivAt
      rw [hhas.deriv]
      simp
    rw [heq.deriv_eq]
    exact hderiv


/-- On an annulus `a < |z| < b` inside a punctured disc of holomorphy, `g` is the sum of a
function holomorphic on `|z| < b` and a function holomorphic on `a < |z|` tending to `0` at
infinity: the Cauchy integrals of `g` over the two boundary circles. -/
private theorem exists_annulus_split {g : ℂ → ℂ} {R a b : ℝ}
    (hg : ∀ z : ℂ, z ≠ 0 → dist z 0 < R → DifferentiableAt ℂ g z)
    (ha : 0 < a) (hab : a < b) (hbR : b < R) :
    ∃ gPlus gMinus : ℂ → ℂ,
      DifferentiableOn ℂ gPlus (Metric.ball (0 : ℂ) b) ∧
      DifferentiableOn ℂ gMinus {z | a < ‖z‖} ∧
      (∀ ε > 0, ∃ Rr : ℝ, ∀ z : ℂ, Rr < ‖z‖ → ‖gMinus z‖ < ε) ∧
      ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → g z = gPlus z + gMinus z := by
  classical
  have hb : 0 < b := lt_trans ha hab
  have hdistnorm : ∀ z : ℂ, dist z (0 : ℂ) = ‖z‖ := dist_zero_right
  have hgAt : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → DifferentiableAt ℂ g z := by
    intro z hz0 hzR
    exact hg z hz0 (by rwa [hdistnorm])
  have hcontSphere : ∀ Rf : ℝ, 0 < Rf → Rf < R →
      ContinuousOn g (Metric.sphere (0 : ℂ) Rf) := by
    intro Rf hRf hRfR z hz
    have hznorm : ‖z‖ = Rf := by
      have h := Metric.mem_sphere.mp hz
      rwa [hdistnorm] at h
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hznorm
      exact hRf.ne' hznorm.symm
    exact (hgAt z hz0 (hznorm ▸ hRfR)).continuousAt.continuousWithinAt
  -- a Cauchy integral over a fixed circle is holomorphic off that circle
  have hCauchyDiff : ∀ (Rf : ℝ) (z : ℂ), 0 < Rf → Rf < R →
      z ∉ Metric.sphere (0 : ℂ) |Rf| →
      DifferentiableAt ℂ
        (fun w => (2 * Real.pi * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w)⁻¹ * g ζ) 0 Rf) z := by
    intro Rf z hRf hRfR hz
    have hInt : CircleIntegrable g 0 Rf :=
      (hcontSphere Rf hRf hRfR).circleIntegrable hRf.le
    have hderiv := Complex.hasDerivAt_circleIntegral_sub_inv_smul
      (f := g) (R := Rf) (c := (0 : ℂ)) (w := z) hInt hz
    have heqfun : (fun w => (2 * Real.pi * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w)⁻¹ * g ζ) 0 Rf) =
        (fun w => (2 * Real.pi * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w)⁻¹ • g ζ) 0 Rf) := rfl
    rw [heqfun]
    exact (hderiv.differentiableAt).const_mul _
  refine ⟨fun z => (2 * Real.pi * Complex.I)⁻¹ *
      circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 b,
    fun z => -((2 * Real.pi * Complex.I)⁻¹ *
      circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a), ?_, ?_, ?_, ?_⟩
  · -- the inner part
    intro z hz
    have hznorm : ‖z‖ < b := by
      have h := Metric.mem_ball.mp hz
      rwa [hdistnorm] at h
    have hnsphere : z ∉ Metric.sphere (0 : ℂ) |b| := by
      rw [Metric.mem_sphere, hdistnorm, abs_of_pos hb]
      exact ne_of_lt hznorm
    exact (hCauchyDiff b z hb hbR hnsphere).differentiableWithinAt
  · -- the outer part
    intro z hz
    have hnsphere : z ∉ Metric.sphere (0 : ℂ) |a| := by
      rw [Metric.mem_sphere, hdistnorm, abs_of_pos ha]
      exact ne_of_gt hz
    exact (hCauchyDiff a z ha (lt_trans hab hbR) hnsphere).neg
      |>.differentiableWithinAt
  · -- the outer part tends to `0` at infinity
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) a).exists_bound_of_continuousOn
      (hcontSphere a ha (lt_trans hab hbR))
    have hMnn : 0 ≤ M := by
      have hmem : (a : ℂ) ∈ Metric.sphere (0 : ℂ) a := by
        rw [Metric.mem_sphere, hdistnorm]
        simp [abs_of_pos ha]
      exact le_trans (norm_nonneg _) (hM _ hmem)
    intro ε hε
    refine ⟨a + a * M / ε + 1, fun z hz => ?_⟩
    have hza : a < ‖z‖ := by
      have hnn : 0 ≤ a * M / ε := by positivity
      linarith
    have hden : 0 < ‖z‖ - a := by linarith
    have hbound : ‖circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a‖ ≤
        2 * Real.pi * a * (M / (‖z‖ - a)) := by
      apply circleIntegral.norm_integral_le_of_norm_le_const ha.le
      intro ζ hζ
      have hζnorm : ‖ζ‖ = a := by
        have h := Metric.mem_sphere.mp hζ
        rwa [hdistnorm] at h
      have hdist : ‖z‖ - a ≤ ‖ζ - z‖ := by
        have h1 : ‖z‖ ≤ ‖ζ‖ + ‖ζ - z‖ := by
          calc ‖z‖ = ‖ζ - (ζ - z)‖ := by rw [sub_sub_self]
            _ ≤ ‖ζ‖ + ‖ζ - z‖ := norm_sub_le _ _
        rw [hζnorm] at h1
        linarith
      have hζM : ‖g ζ‖ ≤ M := hM ζ hζ
      rw [norm_mul, norm_inv]
      calc ‖ζ - z‖⁻¹ * ‖g ζ‖ ≤ (‖z‖ - a)⁻¹ * M :=
          mul_le_mul (inv_anti₀ hden hdist) hζM (norm_nonneg _)
            (inv_nonneg.mpr hden.le)
        _ = M / (‖z‖ - a) := by rw [div_eq_mul_inv, mul_comm]
    have hnormInv : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ =
        (2 * Real.pi)⁻¹ := by simp
    calc ‖-((2 * Real.pi * Complex.I)⁻¹ *
            circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a)‖
        = ‖(2 * Real.pi * Complex.I)⁻¹‖ *
            ‖circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a‖ := by
          rw [norm_neg, norm_mul]
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * a * (M / (‖z‖ - a))) := by
          rw [hnormInv]
          exact mul_le_mul_of_nonneg_left hbound
            (inv_nonneg.mpr (by positivity))
      _ = a * M / (‖z‖ - a) := by field_simp
      _ < ε := by
          rw [div_lt_iff₀ hden]
          have hgt : a * M / ε < ‖z‖ - a := by linarith
          calc a * M = ε * (a * M / ε) := by field
            _ < ε * (‖z‖ - a) := mul_lt_mul_of_pos_left hgt hε
  · -- the Cauchy formula on the annulus
    intro z hz1 hz2
    have hz0' : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz1
      exact (lt_trans ha hz1).false
    have hgAtz : DifferentiableAt ℂ g z :=
      hgAt z hz0' (lt_trans hz2 hbR)
    have hsplit : ∀ Rr : ℝ, 0 < Rr → Rr < R → (‖z‖ < Rr ∨ Rr < ‖z‖) →
        circleIntegral (dslope g z) 0 Rr =
          circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 Rr -
            circleIntegral (fun ζ => (ζ - z)⁻¹ * g z) 0 Rr := by
      intro Rr hRr hRrR hside
      have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) Rr, ζ ≠ z := by
        intro ζ hζ h
        have hζnorm : ‖ζ‖ = Rr := by
          have hh := Metric.mem_sphere.mp hζ
          rwa [hdistnorm] at hh
        rw [h] at hζnorm
        rcases hside with hlt | hlt <;> linarith
      have hcontK : ContinuousOn (fun ζ => (ζ - z)⁻¹ * g ζ)
          (Metric.sphere (0 : ℂ) Rr) := by
        intro ζ hζ
        have hζnorm : ‖ζ‖ = Rr := by
          have hh := Metric.mem_sphere.mp hζ
          rwa [hdistnorm] at hh
        have hζ0 : ζ ≠ 0 := by
          intro h
          rw [h, norm_zero] at hζnorm
          exact hRr.ne' hζnorm.symm
        have hgζ := hgAt ζ hζ0 (hζnorm ▸ hRrR)
        have hζne : ζ - z ≠ 0 := sub_ne_zero.mpr (hne ζ hζ)
        exact (((differentiableAt_id.sub_const z).inv hζne).mul
          hgζ).continuousAt.continuousWithinAt
      have hcontC : ContinuousOn (fun ζ => (ζ - z)⁻¹ * g z)
          (Metric.sphere (0 : ℂ) Rr) := by
        intro ζ hζ
        have hζne : ζ - z ≠ 0 := sub_ne_zero.mpr (hne ζ hζ)
        exact (((differentiableAt_id.sub_const z).inv hζne).mul
          (by fun_prop : DifferentiableAt ℂ (fun _ => g z) ζ)
          ).continuousAt.continuousWithinAt
      have heq : Set.EqOn (dslope g z)
          (fun ζ => (ζ - z)⁻¹ * g ζ - (ζ - z)⁻¹ * g z)
          (Metric.sphere (0 : ℂ) Rr) := by
        intro ζ hζ
        rw [dslope_of_ne g (hne ζ hζ)]
        simp [slope, smul_eq_mul, mul_sub]
      rw [circleIntegral.integral_congr hRr.le heq,
        circleIntegral.integral_sub (hcontK.circleIntegrable hRr.le)
          (hcontC.circleIntegrable hRr.le)]
    have hcout : circleIntegral (fun ζ => (ζ - z)⁻¹ * g z) 0 b =
        (2 * Real.pi * Complex.I) * g z := by
      have h1 : circleIntegral (fun ζ => (ζ - z)⁻¹ * g z) 0 b =
          circleIntegral (fun ζ => (ζ - z)⁻¹) 0 b * g z := by
        have heq : Set.EqOn (fun ζ => (ζ - z)⁻¹ * g z)
            (fun ζ => (ζ - z)⁻¹ • g z) (Metric.sphere (0 : ℂ) b) :=
          fun ζ _ => (smul_eq_mul _ _).symm
        rw [circleIntegral.integral_congr hb.le heq,
          circleIntegral.integral_smul_const]
        rw [smul_eq_mul]
      have hzball : z ∈ Metric.ball (0 : ℂ) b :=
        Metric.mem_ball.mpr (by rw [hdistnorm]; exact hz2)
      rw [h1, circleIntegral.integral_sub_inv_of_mem_ball hzball]
    have hcin : circleIntegral (fun ζ => (ζ - z)⁻¹ * g z) 0 a = 0 := by
      have h1 : circleIntegral (fun ζ => (ζ - z)⁻¹ * g z) 0 a =
          circleIntegral (fun ζ => (ζ - z)⁻¹) 0 a * g z := by
        have heq : Set.EqOn (fun ζ => (ζ - z)⁻¹ * g z)
            (fun ζ => (ζ - z)⁻¹ • g z) (Metric.sphere (0 : ℂ) a) :=
          fun ζ _ => (smul_eq_mul _ _).symm
        rw [circleIntegral.integral_congr ha.le heq,
          circleIntegral.integral_smul_const]
        rw [smul_eq_mul]
      have hzero : circleIntegral (fun ζ => (ζ - z)⁻¹) 0 a = 0 := by
        apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
          ha.le (s := (∅ : Set ℂ)) Set.countable_empty
        · intro ζ hζ
          have hζle : ‖ζ‖ ≤ a := by
            have h := Metric.mem_closedBall.mp hζ
            rwa [hdistnorm] at h
          have hζne : ζ - z ≠ 0 := by
            apply sub_ne_zero.mpr
            intro h
            rw [h] at hζle
            linarith
          exact (DifferentiableAt.inv
            (by fun_prop : DifferentiableAt ℂ (fun ζ => ζ - z) ζ) hζne
            ).continuousAt.continuousWithinAt
        · intro ζ hζ
          have hζlt : ‖ζ‖ < a := by
            have h := Metric.mem_ball.mp hζ.1
            rwa [hdistnorm] at h
          have hζne : ζ - z ≠ 0 := by
            apply sub_ne_zero.mpr
            intro h
            rw [h] at hζlt
            linarith
          exact DifferentiableAt.inv
            (by fun_prop : DifferentiableAt ℂ (fun ζ => ζ - z) ζ) hζne
      rw [h1, hzero, zero_mul]
    have hslope : circleIntegral (dslope g z) 0 b =
        circleIntegral (dslope g z) 0 a := by
      have hnhds : Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a
          ∈ 𝓝 z := by
        apply Filter.mem_of_superset
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
            |>.mem_nhds ⟨hz1, hz2⟩)
        intro ζ hζ
        constructor
        · rw [Metric.mem_closedBall, hdistnorm]
          exact hζ.2.le
        · rw [Metric.mem_ball, hdistnorm]
          exact not_lt.mpr hζ.1.le
      have hcontG : ContinuousOn g
          (Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a) := by
        intro ζ hζ
        have hζle : ‖ζ‖ ≤ b := by
          have h := Metric.mem_closedBall.mp hζ.1
          rwa [hdistnorm] at h
        have hζge : a ≤ ‖ζ‖ := by
          have h : ¬ dist ζ 0 < a := hζ.2
          rw [hdistnorm] at h
          exact le_of_not_gt h
        have hζ0 : ζ ≠ 0 := by
          intro h
          rw [h, norm_zero] at hζge
          exact (lt_of_lt_of_le ha hζge).false
        exact (hgAt ζ hζ0 (lt_of_le_of_lt hζle hbR)
          ).continuousAt.continuousWithinAt
      have hcontS : ContinuousOn (dslope g z)
          (Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a) :=
        (continuousOn_dslope hnhds).mpr ⟨hcontG, hgAtz⟩
      have hdiffS : ∀ ζ ∈ (Metric.ball (0 : ℂ) b \
          Metric.closedBall (0 : ℂ) a) \ ({z} : Set ℂ),
          DifferentiableAt ℂ (dslope g z) ζ := by
        intro ζ hζ
        have hζlt : ‖ζ‖ < b := by
          have h := Metric.mem_ball.mp hζ.1.1
          rwa [hdistnorm] at h
        have hζgt : a < ‖ζ‖ := by
          have h : ¬ dist ζ 0 ≤ a := hζ.1.2
          rw [hdistnorm] at h
          exact lt_of_not_ge h
        have hζ0' : ζ ≠ 0 := by
          intro h
          rw [h, norm_zero] at hζgt
          exact (lt_trans ha hζgt).false
        have hζne : ζ ≠ z := by
          have h := hζ.2
          simpa using h
        exact (differentiableAt_dslope_of_ne hζne).mpr
          (hgAt ζ hζ0' (lt_trans hζlt hbR))
      exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        ha hab.le (Set.countable_singleton z) hcontS hdiffS
    have houter := hsplit b hb hbR (Or.inl hz2)
    have hinner := hsplit a ha (lt_trans hab hbR) (Or.inr hz1)
    rw [hcout] at houter
    rw [hcin, sub_zero] at hinner
    have hid : circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 b -
        circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a =
        (2 * Real.pi * Complex.I) * g z := by
      have hslope' : circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 b -
          (2 * Real.pi * Complex.I) * g z =
          circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a := by
        rw [← houter, ← hinner]
        exact hslope
      linear_combination hslope'
    have h2piNe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
    calc g z = (2 * Real.pi * Complex.I)⁻¹ *
          ((2 * Real.pi * Complex.I) * g z) := by
          rw [inv_mul_cancel_left₀ h2piNe]
      _ = (2 * Real.pi * Complex.I)⁻¹ *
            (circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 b -
              circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a) := by
          rw [← hid]
      _ = (2 * Real.pi * Complex.I)⁻¹ *
            circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 b +
          -((2 * Real.pi * Complex.I)⁻¹ *
            circleIntegral (fun ζ => (ζ - z)⁻¹ * g ζ) 0 a) := by
          ring


/-- Change of variables for normalized circle integrals centred at `0`, under the hypotheses
below. -/
private theorem normCircleIntegral_comp_mul_deriv {g T : ℂ → ℂ}
    {R S ρ₁ ρ₂ : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hg : ∀ z : ℂ, z ≠ 0 → dist z 0 < R → DifferentiableAt ℂ g z)
    (hTdiff : DifferentiableOn ℂ T (Metric.ball (0 : ℂ) S))
    (hT0 : T 0 = 0) (hTder : deriv T 0 ≠ 0)
    (hTmap : ∀ z : ℂ, dist z 0 < S → dist (T z) 0 < R)
    (hTne : ∀ z : ℂ, z ≠ 0 → dist z 0 < S → T z ≠ 0)
    (hρ₁ : 0 < ρ₁) (hρ₁S : ρ₁ < S) (hρ₂ : 0 < ρ₂) (hρ₂R : ρ₂ < R) :
    normCircleIntegral (fun w => g (T w) * deriv T w) 0 ρ₁ =
      normCircleIntegral g 0 ρ₂ := by
  classical
  have h2piNe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hCircZero : ∀ {f : ℂ → ℂ} {ρ : ℝ},
      normCircleIntegral f 0 ρ = 0 → circleIntegral f 0 ρ = 0 := by
    intro f ρ hf
    unfold normCircleIntegral at hf
    exact (mul_eq_zero.mp hf).resolve_left (inv_ne_zero h2piNe)
  have hdistnorm : ∀ z : ℂ, dist z (0 : ℂ) = ‖z‖ := dist_zero_right
  -- regularity of `T` and of the pulled-back function
  have hTAt : ∀ w : ℂ, dist w 0 < S → DifferentiableAt ℂ T w := by
    intro w hw
    have hwball : w ∈ Metric.ball (0 : ℂ) S := Metric.mem_ball.mpr hw
    exact (hTdiff w hwball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hwball)
  have hTAn : ∀ w : ℂ, dist w 0 < S → AnalyticAt ℂ T w := by
    intro w hw
    have hwball : w ∈ Metric.ball (0 : ℂ) S := Metric.mem_ball.mpr hw
    exact hTdiff.analyticAt (Metric.isOpen_ball.mem_nhds hwball)
  have hDerivTAt : ∀ w : ℂ, dist w 0 < S →
      DifferentiableAt ℂ (deriv T) w :=
    fun w hw => (hTAn w hw).deriv.differentiableAt
  have hhAt : ∀ w : ℂ, w ≠ 0 → dist w 0 < S →
      DifferentiableAt ℂ (fun w => g (T w) * deriv T w) w := by
    intro w hw0 hwS
    exact ((hg (T w) (hTne w hw0 hwS) (hTmap w hwS)).comp w
      (hTAt w hwS)).mul (hDerivTAt w hwS)
  -- write `T w = w * U w`, and pick a circle `|w| = ρ0` that `T` maps into `|z| < R / 2`
  obtain ⟨δU, hδU, _hδUS, U, hUdiff, hUne, hTU, hDTU⟩ :=
    exists_eq_mul_slope hS hTdiff hT0 hTder
  have hTcont0 : ContinuousAt T 0 :=
    (hTAt 0 (by rw [dist_self]; exact hS)).continuousAt
  obtain ⟨δc, hδc, hδcT⟩ := Metric.continuousAt_iff.mp hTcont0 (R / 2)
    (by linarith)
  set ρ0 : ℝ := (min (min δU δc) S) / 2 with hρ0def
  have hMpos : 0 < min (min δU δc) S := lt_min (lt_min hδU hδc) hS
  have hρ0 : 0 < ρ0 := by
    rw [hρ0def]
    linarith
  have hρ0U : ρ0 < δU := by
    rw [hρ0def]
    have hle : min (min δU δc) S ≤ δU :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hρ0c : ρ0 < δc := by
    rw [hρ0def]
    have hle : min (min δU δc) S ≤ δc :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hρ0S : ρ0 < S := by
    rw [hρ0def]
    have hle : min (min δU δc) S ≤ S := min_le_right _ _
    linarith
  have hTsphere : ∀ w ∈ Metric.sphere (0 : ℂ) ρ0,
      ‖T w‖ < R / 2 ∧ T w ≠ 0 := by
    intro w hw
    have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
    have hwS : dist w 0 < S := hwdist ▸ hρ0S
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, dist_self] at hwdist
      exact hρ0.ne' hwdist.symm
    have hlt : dist (T w) 0 < R / 2 := by
      have h := hδcT (show dist w 0 < δc from hwdist ▸ hρ0c)
      rwa [hT0] at h
    exact ⟨by rwa [hdistnorm] at hlt, hTne w hw0 hwS⟩
  obtain ⟨wmin, hwminS, hwmin⟩ := (isCompact_sphere (0 : ℂ) ρ0).exists_isMinOn
    ⟨(ρ0 : ℂ), by
      rw [Metric.mem_sphere, hdistnorm]
      simp [abs_of_pos hρ0]⟩
    (f := fun w => ‖T w‖) (by
      intro w hw
      have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
      exact ((hTAt w (hwdist ▸ hρ0S)).continuousAt.norm).continuousWithinAt)
  set r₁ : ℝ := ‖T wmin‖ / 2 with hr₁def
  set r₂ : ℝ := R / 2 with hr₂def
  have hmpos : 0 < ‖T wmin‖ :=
    norm_pos_iff.mpr (hTsphere wmin hwminS).2
  have hr₁ : 0 < r₁ := by
    rw [hr₁def]
    linarith
  have hr₁r₂ : r₁ < r₂ := by
    have hlt := (hTsphere wmin hwminS).1
    rw [hr₁def, hr₂def]
    linarith
  have hTann : ∀ w ∈ Metric.sphere (0 : ℂ) ρ0,
      r₁ < ‖T w‖ ∧ ‖T w‖ < r₂ := by
    intro w hw
    refine ⟨?_, (hTsphere w hw).1⟩
    have hle : ‖T wmin‖ ≤ ‖T w‖ := hwmin hw
    rw [hr₁def]
    linarith
  -- decompose `g` on an annulus containing the image of that circle
  obtain ⟨gPlus, gMinus, hPlusDiff, hMinusDiff, hMinusDecay, hSplit⟩ :=
    exists_annulus_split hg hr₁ hr₁r₂ (by rw [hr₂def]; linarith)
  obtain ⟨b, B, hMinusEq, hBDiffPt⟩ :=
    exists_eq_mul_inv_add_deriv hr₁ hMinusDiff hMinusDecay
  have hBDiff : DifferentiableOn ℂ B {z | r₁ < ‖z‖} :=
    fun z hz => (hBDiffPt z hz).differentiableWithinAt
  have hBAn : ∀ z : ℂ, r₁ < ‖z‖ → AnalyticAt ℂ B z := by
    intro z hz
    exact hBDiff.analyticAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  have hPlusAt : ∀ z : ℂ, dist z 0 < r₂ → DifferentiableAt ℂ gPlus z := by
    intro z hz
    have hzball : z ∈ Metric.ball (0 : ℂ) r₂ := Metric.mem_ball.mpr hz
    exact (hPlusDiff z hzball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hzball)
  have hMinusAt : ∀ z : ℂ, r₁ < ‖z‖ → DifferentiableAt ℂ gMinus z := by
    intro z hz
    exact (hMinusDiff z hz).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  -- the normalized integral of `g` is `b`
  set ρz : ℝ := (r₁ + r₂) / 2 with hρzdef
  have hρz1 : r₁ < ρz := by
    rw [hρzdef]
    linarith
  have hρz2 : ρz < r₂ := by
    rw [hρzdef]
    linarith
  have hρzpos : 0 < ρz := lt_trans hr₁ hρz1
  have hρzR : ρz < R := by
    rw [hr₂def] at hρz2
    linarith
  have hCircInv : ∀ ρ : ℝ, ρ ≠ 0 →
      circleIntegral (fun z => z⁻¹) 0 ρ = 2 * Real.pi * Complex.I := by
    intro ρ hρ
    have h := circleIntegral.integral_sub_center_inv (0 : ℂ) hρ
    simpa using h
  have hResG : normCircleIntegral g 0 ρz = b := by
    have hplusCirc : circleIntegral gPlus 0 ρz = 0 :=
      hCircZero (normCircleIntegral_eq_zero_of_ball
        hρzpos hρz2 hPlusAt)
    have hminusCirc : circleIntegral gMinus 0 ρz =
        b * (2 * Real.pi * Complex.I) := by
      have hcontB : ContinuousOn (fun z => b * z⁻¹)
          (Metric.sphere (0 : ℂ) ρz) := by
        intro z hz
        have hz0 : z ≠ 0 := by
          intro h
          rw [h, Metric.mem_sphere, dist_self] at hz
          exact hρzpos.ne hz
        exact (((hasDerivAt_inv hz0).const_mul b).differentiableAt
          ).continuousAt.continuousWithinAt
      have hcontD : ContinuousOn (deriv B) (Metric.sphere (0 : ℂ) ρz) := by
        intro z hz
        have hznorm : ‖z‖ = ρz := by
          have h := Metric.mem_sphere.mp hz
          rwa [hdistnorm] at h
        exact ((hBAn z (hznorm ▸ hρz1)).deriv.differentiableAt
          |>.continuousAt).continuousWithinAt
      have hcong : circleIntegral gMinus 0 ρz =
          circleIntegral (fun z => b * z⁻¹ + deriv B z) 0 ρz :=
        circleIntegral.integral_congr hρzpos.le (by
          intro z hz
          have hznorm : ‖z‖ = ρz := by
            have h := Metric.mem_sphere.mp hz
            rwa [hdistnorm] at h
          exact hMinusEq z (hznorm ▸ hρz1))
      rw [hcong, circleIntegral.integral_add
        (hcontB.circleIntegrable hρzpos.le)
        (hcontD.circleIntegrable hρzpos.le)]
      have hderiv0 : circleIntegral (deriv B) 0 ρz = 0 :=
        circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρzpos.le (by
          intro z hz
          have hznorm : ‖z‖ = ρz := by
            have h := Metric.mem_sphere.mp hz
            rwa [hdistnorm] at h
          exact (hBDiffPt z (hznorm ▸ hρz1)).hasDerivAt.hasDerivWithinAt)
      rw [hderiv0, add_zero, circleIntegral.integral_const_mul,
        hCircInv ρz hρzpos.ne']
    have hcongG : circleIntegral g 0 ρz =
        circleIntegral (fun z => gPlus z + gMinus z) 0 ρz :=
      circleIntegral.integral_congr hρzpos.le (by
        intro z hz
        have hznorm : ‖z‖ = ρz := by
          have h := Metric.mem_sphere.mp hz
          rwa [hdistnorm] at h
        exact hSplit z (hznorm ▸ hρz1) (hznorm ▸ hρz2))
    have hplusCont : ContinuousOn gPlus (Metric.sphere (0 : ℂ) ρz) := by
      intro z hz
      have hznorm : ‖z‖ = ρz := by
        have h := Metric.mem_sphere.mp hz
        rwa [hdistnorm] at h
      exact (hPlusAt z (by rw [hdistnorm, hznorm]; exact hρz2)
        ).continuousAt.continuousWithinAt
    have hminusCont : ContinuousOn gMinus (Metric.sphere (0 : ℂ) ρz) := by
      intro z hz
      have hznorm : ‖z‖ = ρz := by
        have h := Metric.mem_sphere.mp hz
        rwa [hdistnorm] at h
      exact (hMinusAt z (hznorm ▸ hρz1)).continuousAt.continuousWithinAt
    have hcirc : circleIntegral g 0 ρz = b * (2 * Real.pi * Complex.I) := by
      rw [hcongG, circleIntegral.integral_add
        (hplusCont.circleIntegrable hρzpos.le)
        (hminusCont.circleIntegrable hρzpos.le), hplusCirc, hminusCirc,
        zero_add]
    unfold normCircleIntegral
    rw [hcirc]
    have hcalc : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (b * (2 * Real.pi * Complex.I)) =
        b * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (2 * Real.pi * Complex.I)) := by ring
    rw [hcalc, inv_mul_cancel₀ h2piNe, mul_one]
  have hρ0min : ρ0 < min δc S := by
    rw [hρ0def]
    have h1 : min (min δU δc) S ≤ min δc S :=
      min_le_min (min_le_right _ _) le_rfl
    linarith
  -- and so is that of the pulled-back function
  have hResH : normCircleIntegral
      (fun w => g (T w) * deriv T w) 0 ρ0 = b := by
    have hPAt : ∀ w : ℂ, dist w 0 < min δc S →
        DifferentiableAt ℂ (fun w => gPlus (T w) * deriv T w) w := by
      intro w hw
      have hwS : dist w 0 < S := lt_of_lt_of_le hw (min_le_right _ _)
      have hwδc : dist w 0 < δc := lt_of_lt_of_le hw (min_le_left _ _)
      have hTwlt : dist (T w) 0 < r₂ := by
        have h := hδcT hwδc
        rw [hT0, hr₂def] at h
        exact h
      exact ((hPlusAt (T w) hTwlt).comp w (hTAt w hwS)).mul
        (hDerivTAt w hwS)
    have hAAt : ∀ w : ℂ, dist w 0 < δU →
        DifferentiableAt ℂ (fun w => b * (deriv U w / U w)) w := by
      intro w hw
      have hwball : w ∈ Metric.ball (0 : ℂ) δU := Metric.mem_ball.mpr hw
      have hUAtw : DifferentiableAt ℂ U w :=
        (hUdiff w hwball).differentiableAt (Metric.isOpen_ball.mem_nhds hwball)
      have hUAn : AnalyticAt ℂ U w :=
        hUdiff.analyticAt (Metric.isOpen_ball.mem_nhds hwball)
      exact ((hUAn.deriv.differentiableAt).div hUAtw
        (hUne w hwball)).const_mul b
    have hcircP : circleIntegral (fun w => gPlus (T w) * deriv T w) 0 ρ0
        = 0 :=
      hCircZero (normCircleIntegral_eq_zero_of_ball
        hρ0 hρ0min hPAt)
    have hcircA : circleIntegral (fun w => b * (deriv U w / U w)) 0 ρ0
        = 0 :=
      hCircZero (normCircleIntegral_eq_zero_of_ball
        hρ0 hρ0U hAAt)
    have hcircD : circleIntegral
        (fun w => deriv B (T w) * deriv T w) 0 ρ0 = 0 := by
      refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := B ∘ T) hρ0.le
        fun w hw => ?_
      have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
      have hTwann := hTann w hw
      have hBhas : HasDerivAt (B ∘ T) (deriv B (T w) * deriv T w) w :=
        (hBDiffPt (T w) hTwann.1).hasDerivAt.comp w
          (hTAt w (hwdist ▸ hρ0S)).hasDerivAt
      exact hBhas.hasDerivWithinAt
    have hsphereEq : ∀ w ∈ Metric.sphere (0 : ℂ) ρ0,
        (fun w => g (T w) * deriv T w) w =
          (fun w => gPlus (T w) * deriv T w) w +
            (fun w => b * w⁻¹) w +
            (fun w => b * (deriv U w / U w)) w +
            (fun w => deriv B (T w) * deriv T w) w := by
      intro w hw
      have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
      have hwnorm : ‖w‖ = ρ0 := by rwa [hdistnorm] at hwdist
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hwnorm
        exact hρ0.ne' hwnorm.symm
      have hwS : dist w 0 < S := hwdist ▸ hρ0S
      have hTwann := hTann w hw
      have hwballU : w ∈ Metric.ball (0 : ℂ) δU :=
        Metric.mem_ball.mpr (by rw [hdistnorm, hwnorm]; exact hρ0U)
      have hUwne : U w ≠ 0 := hUne w hwballU
      have hquot : (T w)⁻¹ * deriv T w = w⁻¹ + deriv U w / U w := by
        rw [hTU w hwballU, hDTU w hwballU]
        field_simp
      have hmid : b * ((T w)⁻¹ * deriv T w) =
          b * w⁻¹ + b * (deriv U w / U w) := by
        rw [hquot]
        ring
      change g (T w) * deriv T w =
        gPlus (T w) * deriv T w + b * w⁻¹ + b * (deriv U w / U w) +
          deriv B (T w) * deriv T w
      rw [hSplit (T w) hTwann.1 hTwann.2, hMinusEq (T w) hTwann.1]
      linear_combination hmid
    have hcontPiece : ∀ (F : ℂ → ℂ),
        (∀ w ∈ Metric.sphere (0 : ℂ) ρ0, DifferentiableAt ℂ F w) →
        ContinuousOn F (Metric.sphere (0 : ℂ) ρ0) :=
      fun F hF z hz => (hF z hz).continuousAt.continuousWithinAt
    have hIntP : CircleIntegrable
        (fun w => gPlus (T w) * deriv T w) 0 ρ0 :=
      (hcontPiece _ (fun w hw => hPAt w (by
        have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
        rw [hwdist]
        exact hρ0min))).circleIntegrable hρ0.le
    have hIntInv : CircleIntegrable (fun w => b * w⁻¹) 0 ρ0 :=
      (hcontPiece _ (fun w hw => by
        have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
        have hw0 : w ≠ 0 := by
          intro h
          rw [h, dist_self] at hwdist
          exact hρ0.ne' hwdist.symm
        exact (differentiableAt_id.inv hw0).const_mul b)).circleIntegrable
          hρ0.le
    have hIntA : CircleIntegrable
        (fun w => b * (deriv U w / U w)) 0 ρ0 :=
      (hcontPiece _ (fun w hw => hAAt w (by
        have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
        rw [hwdist]; exact hρ0U))).circleIntegrable hρ0.le
    have hIntD : CircleIntegrable
        (fun w => deriv B (T w) * deriv T w) 0 ρ0 :=
      (hcontPiece _ (fun w hw => by
        have hwdist : dist w 0 = ρ0 := Metric.mem_sphere.mp hw
        have hTwann := hTann w hw
        exact (((hBAn (T w) hTwann.1).deriv.differentiableAt.comp w
          (hTAt w (hwdist ▸ hρ0S))).mul
            (hDerivTAt w (hwdist ▸ hρ0S))))).circleIntegrable hρ0.le
    have hcirc : circleIntegral (fun w => g (T w) * deriv T w) 0 ρ0 =
        b * (2 * Real.pi * Complex.I) := by
      have hcong : circleIntegral (fun w => g (T w) * deriv T w) 0 ρ0 =
          circleIntegral (fun w => gPlus (T w) * deriv T w +
            b * w⁻¹ + b * (deriv U w / U w) +
            deriv B (T w) * deriv T w) 0 ρ0 :=
        circleIntegral.integral_congr hρ0.le hsphereEq
      have hinv : circleIntegral (fun w => b * w⁻¹) 0 ρ0 =
          b * (2 * Real.pi * Complex.I) := by
        rw [circleIntegral.integral_const_mul, hCircInv ρ0 hρ0.ne']
      have hIntPI : CircleIntegrable
          (fun w => gPlus (T w) * deriv T w + b * w⁻¹) 0 ρ0 :=
        hIntP.add hIntInv
      have hIntPIA : CircleIntegrable
          (fun w => gPlus (T w) * deriv T w + b * w⁻¹ +
            b * (deriv U w / U w)) 0 ρ0 :=
        hIntPI.add hIntA
      rw [hcong, circleIntegral.integral_add hIntPIA hIntD,
        circleIntegral.integral_add hIntPI hIntA,
        circleIntegral.integral_add hIntP hIntInv,
        hcircP, hinv, hcircA, hcircD]
      ring
    unfold normCircleIntegral
    rw [hcirc]
    have hcalc : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (b * (2 * Real.pi * Complex.I)) =
        b * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (2 * Real.pi * Complex.I)) := by ring
    rw [hcalc, inv_mul_cancel₀ h2piNe, mul_one]
  -- move both integrals to the given radii
  have hHtrans : normCircleIntegral
      (fun w => g (T w) * deriv T w) 0 ρ₁ =
      normCircleIntegral (fun w => g (T w) * deriv T w) 0 ρ0 :=
    normCircleIntegral_eq_of_punctured hρ₁ hρ₁S hρ0 hρ0S hhAt
  have hGtrans : normCircleIntegral g 0 ρ₂ =
      normCircleIntegral g 0 ρz :=
    normCircleIntegral_eq_of_punctured hρ₂ hρ₂R hρzpos hρzR hg
  rw [hHtrans, hGtrans, hResH, hResG]


/-! ### Residues of functions holomorphic on a punctured disc -/

private theorem exists_punctured_ball {p : ℂ → Prop} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, p z) :
    ∃ R > 0, ∀ z : ℂ, z ≠ a → dist z a < R → p z := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
  exact ⟨R, hR, fun z hz hzR => h hzR hz⟩

private theorem residue_eq_of_punctured {f : ℂ → E} {a : ℂ} {R r : ℝ}
    (hf : ∀ z : ℂ, z ≠ a → dist z a < R → DifferentiableAt ℂ f z) (hr : 0 < r) (hrR : r < R) :
    residue f a = (2 * π * I)⁻¹ • ∮ z in C(a, r), f z :=
  residue_eq_circleIntegral
    (fun z hz => (hf z hz.2 (lt_of_le_of_lt hz.1 hrR)).differentiableWithinAt) hr subset_rfl

/-- **Additivity of the residue.** If `f` and `g` are holomorphic on a punctured neighbourhood of
`a`, the residue of `f + g` at `a` is the sum of their residues. -/
theorem residue_add {f g : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z) :
    residue (fun z => f z + g z) a = residue f a + residue g a := by
  obtain ⟨R, hR, hfg⟩ := exists_punctured_ball (hf.and hg)
  have h1 : ∀ z : ℂ, z ≠ a → dist z a < R → DifferentiableAt ℂ f z :=
    fun z h h' => (hfg z h h').1
  have h2 : ∀ z : ℂ, z ≠ a → dist z a < R → DifferentiableAt ℂ g z :=
    fun z h h' => (hfg z h h').2
  rw [residue_eq_of_punctured (f := fun z => f z + g z)
      (fun z h h' => (h1 z h h').add (h2 z h h')) (half_pos hR)
      (half_lt_self hR), residue_eq_of_punctured h1 (half_pos hR) (half_lt_self hR),
    residue_eq_of_punctured h2 (half_pos hR) (half_lt_self hR),
    circleIntegral.integral_add (circleIntegrable_of_punctured (half_pos hR) (half_lt_self hR) h1)
      (circleIntegrable_of_punctured (half_pos hR) (half_lt_self hR) h2), smul_add]

/-- If `f` and `g` are holomorphic on a punctured neighbourhood of `a`, the residue of `f - g` at
`a` is the difference of their residues. -/
theorem residue_sub {f g : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z) :
    residue (fun z => f z - g z) a = residue f a - residue g a := by
  obtain ⟨R, hR, hfg⟩ := exists_punctured_ball (hf.and hg)
  have h1 : ∀ z : ℂ, z ≠ a → dist z a < R → DifferentiableAt ℂ f z :=
    fun z h h' => (hfg z h h').1
  have h2 : ∀ z : ℂ, z ≠ a → dist z a < R → DifferentiableAt ℂ g z :=
    fun z h h' => (hfg z h h').2
  rw [residue_eq_of_punctured (f := fun z => f z - g z)
      (fun z h h' => (h1 z h h').sub (h2 z h h')) (half_pos hR)
      (half_lt_self hR), residue_eq_of_punctured h1 (half_pos hR) (half_lt_self hR),
    residue_eq_of_punctured h2 (half_pos hR) (half_lt_self hR),
    circleIntegral.integral_sub (circleIntegrable_of_punctured (half_pos hR) (half_lt_self hR) h1)
      (circleIntegrable_of_punctured (half_pos hR) (half_lt_self hR) h2), smul_sub]

/-- **Homogeneity of the residue.** If `f` is holomorphic on a punctured neighbourhood of `a`, the
residue of `c • f` at `a` is `c` times the residue of `f`. -/
theorem residue_smul (c : ℂ) {f : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) :
    residue (fun z => c • f z) a = c • residue f a := by
  obtain ⟨R, hR, hfR⟩ := exists_punctured_ball hf
  rw [residue_eq_of_punctured (f := fun z => c • f z)
      (fun z h h' => (hfR z h h').const_smul c) (half_pos hR)
      (half_lt_self hR), residue_eq_of_punctured hfR (half_pos hR) (half_lt_self hR),
    circleIntegral.integral_smul, smul_comm]

/-- If `f : ℂ → ℂ` is holomorphic on a punctured neighbourhood of `a`, the residue of `c * f` at
`a` is `c` times the residue of `f`. -/
theorem residue_const_mul (c : ℂ) {f : ℂ → ℂ} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) :
    residue (fun z => c * f z) a = c * residue f a :=
  residue_smul c hf

/-- The residue of `(z - a)⁻¹` at `a` is `1`. -/
theorem residue_sub_inv (a : ℂ) : residue (fun z => (z - a)⁻¹) a = 1 := by
  rw [residue_eq_circleIntegral (f := fun z => (z - a)⁻¹) (Ω := closedBall a 1)
      (fun z hz => ((differentiableAt_id.sub_const a).inv
        (sub_ne_zero.2 hz.2)).differentiableWithinAt) one_pos subset_rfl,
    circleIntegral.integral_sub_center_inv a one_ne_zero, smul_eq_mul,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-- The residue at `a` of a function holomorphic on a neighbourhood of `a` is `0`. -/
theorem residue_eq_zero_of_eventually_differentiableAt {f : ℂ → E} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z) : residue f a = 0 := by
  obtain ⟨R, hR, hfR⟩ := Metric.eventually_nhds_iff.1 hf
  have hr : 0 < R / 2 := half_pos hR
  rw [residue_eq_of_punctured (fun z _ h => hfR h) hr (half_lt_self hR),
    circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun z hz => (hfR (lt_of_le_of_lt hz (half_lt_self hR))).continuousAt.continuousWithinAt)
      (fun z hz => hfR (lt_trans hz.1 (half_lt_self hR))), smul_zero]

omit [CompleteSpace E] in
private theorem circleIntegral_comp_add_const (f : ℂ → E) (a c : ℂ) (r : ℝ) :
    (∮ z in C(a, r), f (z + c)) = ∮ z in C(a + c, r), f z := by
  simp only [circleIntegral, deriv_circleMap]
  congr 1
  funext θ
  congr 2
  simp only [circleMap]
  ring

/-- **Translation invariance of the residue.** For every `f : ℂ → E` and `a c : ℂ`, the residue of
`z ↦ f (z + c)` at `a` is the residue of `f` at `a + c`. -/
theorem residue_comp_add_const (f : ℂ → E) (a c : ℂ) :
    residue (fun z => f (z + c)) a = residue f (a + c) := by
  simp only [residue, circleIntegral_comp_add_const]

/-! ### Change of variables -/

/-- The change of variables formula for residues, centred at `0`. -/
private theorem residue_comp_mul_deriv_zero {g T : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ g z) (hT : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ T w)
    (hT0 : T 0 = 0) (hT' : deriv T 0 ≠ 0) :
    residue (fun w => g (T w) * deriv T w) 0 = residue g 0 := by
  obtain ⟨R, hR, hgR⟩ := exists_punctured_ball hg
  obtain ⟨S₀, hS₀, hTS₀⟩ := Metric.eventually_nhds_iff.1 hT
  have hTdiff₀ : DifferentiableOn ℂ T (ball 0 S₀) :=
    fun w hw => (hTS₀ hw).differentiableWithinAt
  obtain ⟨δU, hδU, hδUS, U, -, hUne, hTU, -⟩ := exists_eq_mul_slope hS₀ hTdiff₀ hT0 hT'
  obtain ⟨δc, hδc, hδcT⟩ :=
    Metric.continuousAt_iff.1 (hTS₀ (mem_ball_self hS₀)).continuousAt R hR
  set S := min δU δc with hSdef
  have hS : 0 < S := lt_min hδU hδc
  have hSU : S ≤ δU := min_le_left _ _
  have hTdiff : DifferentiableOn ℂ T (ball 0 S) :=
    hTdiff₀.mono (ball_subset_ball (hSU.trans hδUS))
  have hTmap : ∀ z : ℂ, dist z 0 < S → dist (T z) 0 < R := fun z hz => by
    have h := hδcT (lt_of_lt_of_le hz (min_le_right _ _))
    rwa [hT0] at h
  have hTne : ∀ z : ℂ, z ≠ 0 → dist z 0 < S → T z ≠ 0 := fun z hz0 hz => by
    have hzU : z ∈ ball (0 : ℂ) δU := mem_ball.2 (lt_of_lt_of_le hz hSU)
    rw [hTU z hzU]
    exact mul_ne_zero hz0 (hUne z hzU)
  have hpull : ∀ w : ℂ, w ≠ 0 → dist w 0 < S →
      DifferentiableAt ℂ (fun w => g (T w) * deriv T w) w := fun w hw0 hw => by
    have hwS : w ∈ ball (0 : ℂ) S := mem_ball.2 hw
    have hTw : DifferentiableAt ℂ T w := hTdiff.differentiableAt (isOpen_ball.mem_nhds hwS)
    exact ((hgR (T w) (hTne w hw0 hw) (hTmap w hw)).comp w hTw).mul
      (hTdiff.analyticAt (isOpen_ball.mem_nhds hwS)).deriv.differentiableAt
  have key := normCircleIntegral_comp_mul_deriv hR hS hgR hTdiff hT0 hT' hTmap hTne
    (half_pos hS) (half_lt_self hS) (half_pos hR) (half_lt_self hR)
  rw [residue_eq_of_punctured hpull (half_pos hS) (half_lt_self hS),
    residue_eq_of_punctured hgR (half_pos hR) (half_lt_self hR)]
  simpa only [normCircleIntegral, smul_eq_mul] using key

/-- **Invariance of the residue under a holomorphic change of variables.** Let `φ` be holomorphic
near `w₀` with `φ' w₀ ≠ 0`, and let `f` be holomorphic on a punctured neighbourhood of `φ w₀`
(the singularity at `φ w₀` may be essential). Then the residue of `w ↦ f (φ w) * φ' w` at `w₀`
equals the residue of `f` at `φ w₀`. -/
theorem residue_comp_mul_deriv {f φ : ℂ → ℂ} {w₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] φ w₀, DifferentiableAt ℂ f z)
    (hφ : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ φ w) (hφ' : deriv φ w₀ ≠ 0) :
    residue (fun w => f (φ w) * deriv φ w) w₀ = residue f (φ w₀) := by
  set g : ℂ → ℂ := fun z => f (z + φ w₀) with hgdef
  set T : ℂ → ℂ := fun w => φ (w + w₀) - φ w₀ with hTdef
  have hderivT : ∀ w, deriv T w = deriv φ (w + w₀) := fun w => by
    rw [hTdef, deriv_sub_const, deriv_comp_add_const]
  have hpull : (fun w => g (T w) * deriv T w) =
      fun w => f (φ (w + w₀)) * deriv φ (w + w₀) := by
    funext w
    rw [hderivT]
    simp only [hgdef, hTdef, sub_add_cancel]
  have hg : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ g z := by
    have ht : Tendsto (fun z => z + φ w₀) (𝓝[≠] 0) (𝓝[≠] (φ w₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.add continuous_const).tendsto' 0 _ (zero_add _)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
    filter_upwards [ht.eventually hf] with z hz
    exact hz.comp z (differentiableAt_id.add_const _)
  have hT : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ T w := by
    have ht : Tendsto (fun w => w + w₀) (𝓝 0) (𝓝 w₀) :=
      (continuous_id.add continuous_const).tendsto' 0 _ (zero_add _)
    filter_upwards [ht.eventually hφ] with w hw
    exact (hw.comp w (differentiableAt_id.add_const _)).sub_const _
  have hT0 : T 0 = 0 := by simp [hTdef]
  have hT' : deriv T 0 ≠ 0 := by rwa [hderivT, zero_add]
  have key := residue_comp_mul_deriv_zero hg hT hT0 hT'
  rw [hpull] at key
  have e1 := residue_comp_add_const (fun w => f (φ w) * deriv φ w) 0 w₀
  have e2 := residue_comp_add_const f 0 (φ w₀)
  rw [zero_add] at e1 e2
  rw [← e1, ← e2]
  exact key

/-- **Invariance of the residue under a holomorphic change of variables**, for `φ` analytic at
`w₀` with `φ' w₀ ≠ 0` and `f` holomorphic on a punctured neighbourhood of `φ w₀`: the residue of
`w ↦ f (φ w) * φ' w` at `w₀` equals the residue of `f` at `φ w₀`. -/
theorem residue_comp_mul_deriv_of_analyticAt {f φ : ℂ → ℂ} {w₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] φ w₀, DifferentiableAt ℂ f z) (hφ : AnalyticAt ℂ φ w₀)
    (hφ' : deriv φ w₀ ≠ 0) :
    residue (fun w => f (φ w) * deriv φ w) w₀ = residue f (φ w₀) :=
  residue_comp_mul_deriv hf (hφ.eventually_analyticAt.mono fun _ h => h.differentiableAt) hφ'

end Complex
