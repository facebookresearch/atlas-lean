/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Residue

import Mathlib.Analysis.Complex.RemovableSingularity
import MathlibExt.Analysis.Complex.CurveIntegralComp
import MathlibExt.Analysis.Complex.ResidueTheorem

/-!
# Invariance of the residue under a holomorphic change of variables

Let `f` be holomorphic on a punctured neighbourhood of `φ w₀`, with an arbitrary isolated
singularity at `φ w₀` (a pole or an essential singularity), and let `φ` be holomorphic near `w₀`
with `deriv φ w₀ ≠ 0`. Then the residue of `w ↦ f (φ w) * deriv φ w` at `w₀` equals the residue of
`f` at `φ w₀` (`Complex.residue_comp_mul_deriv`, with a version for `φ` analytic at `w₀`,
`Complex.residue_comp_mul_deriv_of_analyticAt`). In the language of Riemann surfaces, the residue
of a `1`-form `f(z) dz` at an isolated singularity does not depend on the local coordinate.

The file also proves basic properties of ATLAS's `Complex.residue` for functions holomorphic on a
punctured neighbourhood: additivity and linearity (`Complex.residue_add`, `Complex.residue_sub`,
`Complex.residue_smul`, `Complex.residue_const_mul`), the residue `1` of `(z - a)⁻¹` at `a`
(`Complex.residue_sub_inv`), the vanishing of the residue of a function holomorphic at the point
(`Complex.residue_eq_zero_of_eventually_differentiableAt`), and invariance under translation
(`Complex.residue_comp_add_const`).

## Proof

For a small radius `ρ`, the residue of `(f ∘ φ) * φ'` at `w₀` is the normalized integral over the
circle `C(w₀, ρ)`, which by the change of variables formula for curve integrals
(`Complex.curveIntegral_map'_eq_comp_mul_deriv`) is `(2πi)⁻¹` times the integral of `f` over the
image curve `φ ∘ C(w₀, ρ)`. Near `w₀`, `φ w - φ w₀ = (w - w₀) U w` with `U` holomorphic and
nonvanishing, so `φ' / (φ - φ w₀) = (w - w₀)⁻¹ + U' / U`: the image curve winds once around `φ w₀`,
and it does not wind around the points outside the disc on which `f` is holomorphic away from
`φ w₀`. By Cauchy's
theorem for cycles (`Complex.curveIntegral_eq_sum_circleIntegral`), its integral is the integral
over a small circle about `φ w₀`.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter IV, Corollary 3.13 (the residue of a meromorphic
  `1`-form does not depend on the chart), here in local coordinates and for essential
  singularities as well.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Linearity and basic values -/

section Linearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A function holomorphic on a punctured neighbourhood of `a` is holomorphic on a punctured disc
about `a`. -/
private theorem exists_ball_differentiableAt {f : ℂ → E} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) :
    ∃ R > 0, ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ f z :=
  Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hf)

omit [CompleteSpace E] in
private theorem differentiableOn_ball_diff {f : ℂ → E} {a : ℂ} {R : ℝ}
    (hf : ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f (ball a R \ {a}) :=
  fun z hz ↦ (hf z hz.1 hz.2).differentiableWithinAt

omit [CompleteSpace E] in
private theorem circleIntegrable_of_ball {f : ℂ → E} {a : ℂ} {R r : ℝ}
    (hf : ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ f z) (hr : 0 < r) (hrR : r < R) :
    CircleIntegrable f a r := by
  refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
  rw [mem_sphere] at hz
  refine (hf z (by rw [mem_ball, hz]; exact hrR) ?_).continuousAt.continuousWithinAt
  rintro rfl
  rw [dist_self] at hz
  exact hr.ne hz

private theorem residue_eq_of_ball {f : ℂ → E} {a : ℂ} {R r : ℝ}
    (hf : ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ f z) (hr : 0 < r) (hrR : r < R) :
    residue f a = (2 * π * I)⁻¹ • ∮ z in C(a, r), f z :=
  residue_eq_circleIntegral (Ω := ball a R) (differentiableOn_ball_diff hf) hr
    (closedBall_subset_ball hrR)

omit [CompleteSpace E] in
/-- Two functions holomorphic on punctured neighbourhoods of `a` are both holomorphic on a common
punctured disc about `a`. -/
private theorem exists_ball_differentiableAt₂ {f g : ℂ → E} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) (hg : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z) :
    ∃ R > 0, (∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ f z) ∧
      ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ g z := by
  obtain ⟨R₁, hR₁, hf'⟩ := exists_ball_differentiableAt hf
  obtain ⟨R₂, hR₂, hg'⟩ := exists_ball_differentiableAt hg
  exact ⟨min R₁ R₂, lt_min hR₁ hR₂, fun z hz h ↦ hf' z (ball_subset_ball (min_le_left _ _) hz) h,
    fun z hz h ↦ hg' z (ball_subset_ball (min_le_right _ _) hz) h⟩

/-- **The residue is additive.** If `f` and `g` are holomorphic on a punctured neighbourhood of
`a`, the residue of `f + g` at `a` is the sum of the residues of `f` and `g`. -/
theorem residue_add {f g : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z) :
    residue (fun z ↦ f z + g z) a = residue f a + residue g a := by
  obtain ⟨R, hR, hfR, hgR⟩ := exists_ball_differentiableAt₂ hf hg
  have hr : 0 < R / 2 := half_pos hR
  have hrR : R / 2 < R := half_lt_self hR
  rw [residue_eq_of_ball (f := fun z ↦ f z + g z) (fun z hz h ↦ (hfR z hz h).add (hgR z hz h))
    hr hrR, residue_eq_of_ball hfR hr hrR, residue_eq_of_ball hgR hr hrR,
    circleIntegral.integral_add (circleIntegrable_of_ball hfR hr hrR)
      (circleIntegrable_of_ball hgR hr hrR), smul_add]

/-- **The residue of a difference.** If `f` and `g` are holomorphic on a punctured neighbourhood of
`a`, the residue of `f - g` at `a` is the difference of the residues of `f` and `g`. -/
theorem residue_sub {f g : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z) :
    residue (fun z ↦ f z - g z) a = residue f a - residue g a := by
  obtain ⟨R, hR, hfR, hgR⟩ := exists_ball_differentiableAt₂ hf hg
  have hr : 0 < R / 2 := half_pos hR
  have hrR : R / 2 < R := half_lt_self hR
  rw [residue_eq_of_ball (f := fun z ↦ f z - g z) (fun z hz h ↦ (hfR z hz h).sub (hgR z hz h))
    hr hrR, residue_eq_of_ball hfR hr hrR, residue_eq_of_ball hgR hr hrR,
    circleIntegral.integral_sub (circleIntegrable_of_ball hfR hr hrR)
      (circleIntegrable_of_ball hgR hr hrR), smul_sub]

/-- **The residue is homogeneous.** If `f` is holomorphic on a punctured neighbourhood of `a`, then
for every `c : ℂ` the residue of `z ↦ c • f z` at `a` is `c • residue f a`. -/
theorem residue_smul (c : ℂ) {f : ℂ → E} {a : ℂ} (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) :
    residue (fun z ↦ c • f z) a = c • residue f a := by
  obtain ⟨R, hR, hfR⟩ := exists_ball_differentiableAt hf
  have hr : 0 < R / 2 := half_pos hR
  rw [residue_eq_of_ball (f := fun z ↦ c • f z) (fun z hz h ↦ (hfR z hz h).const_smul c) hr
    (half_lt_self hR), residue_eq_of_ball hfR hr (half_lt_self hR), circleIntegral.integral_smul,
    smul_comm]

/-- If `f : ℂ → ℂ` is holomorphic on a punctured neighbourhood of `a`, then for every `c : ℂ` the
residue of `z ↦ c * f z` at `a` is `c` times the residue of `f`. -/
theorem residue_const_mul (c : ℂ) {f : ℂ → ℂ} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) :
    residue (fun z ↦ c * f z) a = c * residue f a :=
  residue_smul c hf

/-- The residue at `a` of a function holomorphic on a neighbourhood of `a` is `0`. -/
theorem residue_eq_zero_of_eventually_differentiableAt {f : ℂ → E} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z) : residue f a = 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf
  have hr : 0 < R / 2 := half_pos hR
  rw [residue_eq_of_ball (f := f) (fun z hz _ ↦ hball z hz) hr (half_lt_self hR),
    circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun z hz ↦ (hball z (closedBall_subset_ball (half_lt_self hR) hz)).continuousAt
        |>.continuousWithinAt)
      (fun z hz ↦ hball z (ball_subset_ball (half_lt_self hR).le hz.1)), smul_zero]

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
    residue (fun z ↦ f (z + c)) a = residue f (a + c) := by
  simp only [residue, circleIntegral_comp_add_const]

end Linearity

/-- The residue of `z ↦ (z - a)⁻¹` at `a` is `1`. -/
theorem residue_sub_inv (a : ℂ) : residue (fun z ↦ (z - a)⁻¹) a = 1 := by
  rw [residue_eq_of_ball (f := fun z ↦ (z - a)⁻¹) (R := 2) (fun z _ hz ↦
    (differentiableAt_id.sub_const a).inv (sub_ne_zero.mpr hz)) one_pos one_lt_two,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self one_pos), smul_eq_mul,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-! ### Change of variables -/

/-- The circle path agrees with `t ↦ circleMap c r (2 * π * t)` on `[0, 1]`. (This restates a
private helper of `MathlibExt.Analysis.Complex.WindingNumber`.) -/
private theorem circlePath_extend_eqOn (c : ℂ) (r : ℝ) :
    EqOn (circlePath c r).extend (fun t ↦ circleMap c r (2 * π * t)) (Icc 0 1) := fun t ht ↦ by
  rw [Path.extend_apply _ ht]
  rfl

/-- The circle path is differentiable at almost every time of `[0, 1]`. -/
private theorem ae_differentiableAt_circlePath (c : ℂ) (r : ℝ) :
    ∀ᵐ t, t ∈ unitInterval → DifferentiableAt ℝ (circlePath c r).extend t := by
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ),
    MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with t ht0 ht1 ht
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht1)
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ circleMap c r (2 * π * t)) t :=
    (differentiable_circleMap c r _).comp t (differentiableAt_id.const_mul _)
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem (circlePath_extend_eqOn c r))

/-- **The residue does not depend on the holomorphic coordinate.** Let `f` be holomorphic on a
punctured neighbourhood of `φ w₀`, possibly with an essential singularity at `φ w₀`, and let `φ` be
holomorphic on a neighbourhood of `w₀` with `deriv φ w₀ ≠ 0`. Then the residue of
`w ↦ f (φ w) * deriv φ w` at `w₀` equals the residue of `f` at `φ w₀`. -/
theorem residue_comp_mul_deriv {f φ : ℂ → ℂ} {w₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] (φ w₀), DifferentiableAt ℂ f z)
    (hφ : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ φ w) (hφ' : deriv φ w₀ ≠ 0) :
    residue (fun w ↦ f (φ w) * deriv φ w) w₀ = residue f (φ w₀) := by
  set a := φ w₀ with ha
  obtain ⟨R, hR, hgR⟩ := exists_ball_differentiableAt hf
  -- `φ w - a = (w - w₀) * U w` with `U` holomorphic near `w₀` and `U w₀ = deriv φ w₀ ≠ 0`.
  set U := dslope φ w₀
  have hTU : ∀ w, φ w = a + (w - w₀) * U w := fun w ↦ by
    have := sub_smul_dslope φ w₀ w
    rw [smul_eq_mul] at this
    rw [this]
    ring
  obtain ⟨S, hS, hTS⟩ := Metric.eventually_nhds_iff_ball.mp hφ
  have hTdS : DifferentiableOn ℂ φ (ball w₀ S) := fun w hw ↦ (hTS w hw).differentiableWithinAt
  have hUdS : DifferentiableOn ℂ U (ball w₀ S) :=
    (differentiableOn_dslope (ball_mem_nhds w₀ hS)).mpr hTdS
  have hU0 : U w₀ ≠ 0 := by
    change dslope φ w₀ w₀ ≠ 0
    rwa [dslope_same]
  have hUc : ContinuousAt U w₀ :=
    (hUdS.differentiableAt (ball_mem_nhds w₀ hS)).continuousAt
  have hTc : ContinuousAt φ w₀ := (hTS w₀ (mem_ball_self hS)).continuousAt
  -- A disc `ball w₀ ρ₀` on which `φ` is holomorphic, `U` does not vanish and `φ` lands in the disc
  -- `ball a R` on which `f` is holomorphic away from `a`.
  have e₁ : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ S := ball_mem_nhds w₀ hS
  have e₂ : ∀ᶠ w in 𝓝 w₀, φ w ∈ ball a R := hTc.preimage_mem_nhds (ball_mem_nhds a hR)
  obtain ⟨ρ₀, hρ₀, hρ₀prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (e₁.and ((hUc.eventually_ne hU0).and e₂))
  have hsub : ball w₀ ρ₀ ⊆ ball w₀ S := fun w hw ↦ (hρ₀prop w hw).1
  have hTd : DifferentiableOn ℂ φ (ball w₀ ρ₀) := hTdS.mono hsub
  have hUd : DifferentiableOn ℂ U (ball w₀ ρ₀) := hUdS.mono hsub
  have hUne : ∀ w ∈ ball w₀ ρ₀, U w ≠ 0 := fun w hw ↦ (hρ₀prop w hw).2.1
  have hTball : ∀ w ∈ ball w₀ ρ₀, φ w ∈ ball a R := fun w hw ↦ (hρ₀prop w hw).2.2
  have hTne : ∀ w ∈ ball w₀ ρ₀, w ≠ w₀ → φ w ≠ a := fun w hw hne h ↦ by
    have := hTU w
    rw [h, left_eq_add, mul_eq_zero, sub_eq_zero] at this
    exact this.elim hne (hUne w hw)
  have hT'd : DifferentiableOn ℂ (deriv φ) (ball w₀ ρ₀) := hTd.deriv isOpen_ball
  have hU'd : DifferentiableOn ℂ (deriv U) (ball w₀ ρ₀) := hUd.deriv isOpen_ball
  have hderivT : ∀ w ∈ ball w₀ ρ₀, deriv φ w = U w + (w - w₀) * deriv U w := fun w hw ↦ by
    have hUw := (hUd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h := ((hasDerivAt_id w).sub_const w₀).mul hUw |>.const_add a
    rw [show φ = fun w ↦ a + (w - w₀) * U w from funext hTU]
    simpa using h.deriv
  set ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hρρ₀ : ρ < ρ₀ := half_lt_self hρ₀
  -- The left-hand side as an integral over `C(w₀, ρ)`.
  have hh : ∀ w ∈ ball w₀ ρ₀, w ≠ w₀ → DifferentiableAt ℂ (fun w ↦ f (φ w) * deriv φ w) w :=
    fun w hw hne ↦ ((hgR _ (hTball w hw) (hTne w hw hne)).comp w
      (hTd.differentiableAt (isOpen_ball.mem_nhds hw))).mul
      (hT'd.differentiableAt (isOpen_ball.mem_nhds hw))
  rw [residue_eq_of_ball hh hρ hρρ₀]
  -- The image of the circle `C(w₀, ρ)` under `φ`.
  set γ := circlePath w₀ ρ
  have hγ : range γ ⊆ ball w₀ ρ₀ := (range_circlePath_subset w₀ ρ).trans fun w hw ↦ by
    rw [mem_sphere, abs_of_pos hρ] at hw
    rw [mem_ball, hw]
    exact hρρ₀
  have hγw₀ : ∀ w ∈ range γ, w ≠ w₀ := fun w hw h ↦ by
    have := range_circlePath_subset w₀ ρ hw
    rw [h, mem_sphere, dist_self, abs_of_pos hρ] at this
    exact hρ.ne this
  set Γ := γ.map' (hTd.continuousOn.mono hγ)
  have hcv : ∀ k : ℂ → ℂ, ∫ᶜ ζ in Γ, k ζ • ContinuousLinearMap.id ℂ ℂ =
      ∮ w in C(w₀, ρ), k (φ w) * deriv φ w := fun k ↦ by
    rw [curveIntegral_map'_eq_comp_mul_deriv k γ isOpen_ball hTd hγ
      (ae_differentiableAt_circlePath w₀ ρ), curveIntegral_circlePath]
  have hΓ : Γ.IsPiecewiseC1 := by
    refine .of_contDiffOn ?_
    have hc : ContDiffOn ℝ 1 (fun t : ℝ ↦ φ (circleMap w₀ ρ (2 * π * t))) (Icc 0 1) := by
      refine ((hTd.contDiffOn isOpen_ball).restrict_scalars ℝ).comp_contDiff
        ((contDiff_circleMap w₀ ρ).comp (contDiff_const.mul contDiff_id)) (fun t ↦ ?_) |>.contDiffOn
      have h := circleMap_mem_sphere' w₀ ρ (2 * π * t)
      rw [mem_sphere, abs_of_pos hρ] at h
      rw [mem_ball]
      change dist (circleMap w₀ ρ (2 * π * t)) w₀ < ρ₀
      rw [h]
      exact hρρ₀
    exact hc.congr fun t ht ↦ by
      change φ (γ.extend t) = _
      rw [circlePath_extend_eqOn w₀ ρ ht]
  have hΓΩ : range Γ ⊆ ball a R \ {a} := by
    rintro _ ⟨t, rfl⟩
    have hw : γ t ∈ range γ := mem_range_self t
    exact ⟨hTball _ (hγ hw), hTne _ (hγ hw) (hγw₀ _ hw)⟩
  -- Cauchy's theorem for the cycle `Γ - C(a, R / 2)` in the punctured disc.
  have hR2 : 0 < R / 2 := half_pos hR
  have hR2R : R / 2 < R := half_lt_self hR
  have hhom : ∀ z ∉ ball a R \ {a}, windingNumber Γ z =
      ∑ b ∈ ({a} : Finset ℂ), windingNumber (circlePath b (R / 2)) z := by
    intro z hz
    rw [Finset.sum_singleton, windingNumber, hcv]
    rcases (not_and_or.mp hz).symm with hza | hzR
    · -- around `a`: both curves wind once
      obtain rfl : z = a := mem_singleton_iff.mp (not_not.mp hza)
      rw [windingNumber_circlePath_of_mem_ball (mem_ball_self hR2)]
      have hsph : ∀ w ∈ sphere w₀ ρ, w ∈ ball w₀ ρ₀ ∧ w ≠ w₀ := fun w hw ↦ by
        rw [mem_sphere] at hw
        refine ⟨by rw [mem_ball, hw]; exact hρρ₀, fun h ↦ ?_⟩
        rw [h, dist_self] at hw
        exact hρ.ne hw
      have heq : EqOn (fun w ↦ (φ w - a)⁻¹ * deriv φ w)
          (fun w ↦ (w - w₀)⁻¹ + deriv U w / U w) (sphere w₀ ρ) := fun w hw ↦ by
        obtain ⟨hwb, hne⟩ := hsph w hw
        have h1 : φ w - a = (w - w₀) * U w := by rw [hTU w]; ring
        have h2 : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
        have h3 := hUne w hwb
        simp only
        rw [h1, hderivT w hwb]
        field_simp
      have hcl : closedBall w₀ ρ ⊆ ball w₀ ρ₀ := closedBall_subset_ball hρρ₀
      have hq : DifferentiableOn ℂ (fun w ↦ deriv U w / U w) (closedBall w₀ ρ) :=
        (hU'd.div hUd hUne).mono hcl
      rw [circleIntegral.integral_congr hρ.le heq, circleIntegral.integral_add
        ((circleIntegrable_sub_inv_iff).mpr (Or.inr fun h ↦ by
          rw [mem_sphere, dist_self, abs_of_pos hρ] at h
          exact hρ.ne h))
        (hq.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hρ.le),
        circleIntegral.integral_sub_center_inv w₀ hρ.ne',
        circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
          hq.continuousOn fun w hw ↦ hq.differentiableAt (mem_of_superset
            (isOpen_ball.mem_nhds hw.1) ball_subset_closedBall),
        add_zero, inv_mul_cancel₀ two_pi_I_ne_zero]
    · -- around points outside `ball a R`: neither curve winds
      rw [windingNumber_circlePath_of_notMem_closedBall hR2.le fun h ↦ hzR
        (closedBall_subset_ball hR2R h)]
      have hcl : closedBall w₀ ρ ⊆ ball w₀ ρ₀ := closedBall_subset_ball hρρ₀
      have hq : DifferentiableOn ℂ (fun w ↦ (φ w - z)⁻¹ * deriv φ w) (closedBall w₀ ρ) :=
        (((hTd.sub_const z).inv fun w hw h ↦ hzR (sub_eq_zero.mp h ▸ hTball w hw)).mul
          hT'd).mono hcl
      rw [circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
        hq.continuousOn fun w hw ↦ hq.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds
          hw.1) ball_subset_closedBall), mul_zero]
  have key := curveIntegral_eq_sum_circleIntegral ((isOpen_ball).sdiff isClosed_singleton) hΓ hΓΩ
    (F := {a}) (r := fun _ ↦ R / 2) (fun b hb ↦ by
      rw [Finset.mem_singleton] at hb
      subst hb
      intro z hz
      rw [mem_sphere, abs_of_pos hR2] at hz
      refine ⟨by rw [mem_ball, hz]; exact hR2R, fun h ↦ ?_⟩
      rw [mem_singleton_iff] at h
      rw [h, dist_self] at hz
      exact hR2.ne hz) hhom (differentiableOn_ball_diff hgR)
  rw [hcv, Finset.sum_singleton] at key
  rw [key, residue_eq_of_ball hgR hR2 hR2R]

/-- **Invariance of the residue under an analytic coordinate change.** Let `f` be holomorphic on a
punctured neighbourhood of `φ w₀` and let `φ` be analytic at `w₀` with `deriv φ w₀ ≠ 0`. Then the
residue of `w ↦ f (φ w) * deriv φ w` at `w₀` equals the residue of `f` at `φ w₀`. -/
theorem residue_comp_mul_deriv_of_analyticAt {f φ : ℂ → ℂ} {w₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] (φ w₀), DifferentiableAt ℂ f z) (hφ : AnalyticAt ℂ φ w₀)
    (hφ' : deriv φ w₀ ≠ 0) :
    residue (fun w ↦ f (φ w) * deriv φ w) w₀ = residue f (φ w₀) :=
  residue_comp_mul_deriv hf (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hφ'

end Complex
