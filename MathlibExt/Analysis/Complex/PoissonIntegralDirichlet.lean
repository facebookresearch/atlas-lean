/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The Dirichlet problem on a disc via the Poisson integral

For a real function `g` that is continuous on the unit circle, this file constructs a function on
the closed unit disc that is harmonic inside, continuous up to the boundary and equal to `g` on the
circle, using the Poisson integral built from Mathlib's `poissonKernel`. It then transfers the
result to an arbitrary disc of centre `c` and radius `R > 0` by an affine change of variables.

The Poisson integral `Complex.poissonIntegral g w` averages `poissonKernel 0 w • g` over the unit
circle. Off the circle it is the real part of the Herglotz integral `Complex.herglotzIntegral g`,
which Mathlib shows to be analytic, so the Poisson integral is harmonic on the open disc. On any
circle `sphere c R` the kernel `poissonKernel c w` is nonnegative for `w ∈ ball c R` (from Mathlib's
lower bound `le_re_herglotzRieszKernel`) and has average `1` (Mathlib's representation formula
applied to the constant `1`); on the unit circle it is uniformly small away from a boundary point
`ζ₀` at points close to `ζ₀`. From these approximate-identity properties, the Poisson extension
tends to `g ζ₀` at a boundary point `ζ₀` within the closed disc, and the Poisson integral tends to
`g ζ₀` radially.

## Main definitions

* `Complex.poissonIntegral g`, `Complex.herglotzIntegral g`: the Poisson and Herglotz integrals of
  boundary data `g` on the unit circle.
* `Complex.poissonExtension g`: the Poisson integral inside the open unit disc and `g` elsewhere.
* `Complex.discPoissonIntegral u c R`, `Complex.discHerglotzIntegral u c R`,
  `Complex.discPoissonExtension u c R`: the same objects for the disc of centre `c` and radius `R`;
  `Complex.discPoissonIntegral_eq_circleAverage_poissonKernel_smul` writes the first as the average
  of `poissonKernel c w • u` over `sphere c R`.

## Main results

* `Complex.harmonicOnNhd_poissonIntegral`: the Poisson integral of data continuous on the circle
  is harmonic on the open unit disc; `Complex.analyticOnNhd_herglotzIntegral` and
  `Complex.poissonIntegral_eq_re_herglotzIntegral` show it is the real part of an analytic
  function there.
* `Complex.poissonKernel_nonneg`, `Complex.circleAverage_poissonKernel`: on any disc the kernel is
  nonnegative and has average `1`; `Complex.poissonKernel_le_of_norm_sub_ge_of_close_zero_one`:
  on the unit disc it concentrates at boundary points.
* `Complex.tendsto_poissonExtension_nhdsWithin_closedBall`,
  `Complex.tendsto_poissonIntegral_radial`: boundary limits equal the boundary data.
* `Complex.dirichletProblem_poissonExtension`: **Dirichlet problem on the unit disc**:
  `Complex.poissonExtension g` is harmonic on the open disc, continuous on the closed disc, and
  equal to `g` on the circle.
* `Complex.dirichletProblem_discPoissonExtension`: the same on any disc with `R > 0`.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4, Section 6 (Poisson's formula and
  Schwarz's theorem).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Set Filter Topology

namespace Complex

/-- The Poisson integral of `g : ℂ → ℝ` at `w`: the average over the unit circle of
`poissonKernel 0 w • g`. Only the values of `g` on the unit circle matter. -/
noncomputable def poissonIntegral (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel 0 w • g) 0 1

/-- The Herglotz integral of `g : ℂ → ℝ` at `w`: the average over the unit circle of
`herglotzRieszKernel 0 w ζ • (g ζ : ℂ)`. If `g` is continuous on the unit circle, then off the
circle its real part is `poissonIntegral g w` (`Complex.poissonIntegral_eq_re_herglotzIntegral`). -/
noncomputable def herglotzIntegral (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 1

private theorem ball_one_subset_sphere_one_compl :
    Metric.ball (0 : ℂ) 1 ⊆ (Metric.sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
  intro w hw
  simp only [abs_one, Set.mem_compl_iff, mem_sphere_iff_norm, mem_ball_iff_norm,
    sub_zero] at hw ⊢
  exact ne_of_lt hw

private theorem circleIntegrable_ofReal_of_continuousOn_sphere {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 1 := by
  have h1 : ContinuousOn (fun ζ => (g ζ : ℂ)) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  exact h1.circleIntegrable (by norm_num)

/-- If `g` is continuous on the unit circle and `w` is not on it, `poissonIntegral g w` is the
real part of `herglotzIntegral g w`. -/
theorem poissonIntegral_eq_re_herglotzIntegral {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∉ Metric.sphere (0 : ℂ) 1) :
    poissonIntegral g w = (herglotzIntegral g w).re := by
  replace hw : w ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
  have hgR : CircleIntegrable g 0 1 := hg.circleIntegrable (by norm_num)
  unfold poissonIntegral herglotzIntegral
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (re_circleAverage_herglotzRieszKernel_smul hgR hw).symm

/-- If `g` is continuous on the unit circle, `herglotzIntegral g` is analytic on the open unit
disc. -/
theorem analyticOnNhd_herglotzIntegral {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (herglotzIntegral g) (Metric.ball (0 : ℂ) 1) := by
  have h := analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (f := fun ζ => (g ζ : ℂ)) (R := 1)
    (circleIntegrable_ofReal_of_continuousOn_sphere hg)
  have h2 := h.mono ball_one_subset_sphere_one_compl
  unfold herglotzIntegral
  exact h2

/-- **The Poisson integral is harmonic.** If `g` is continuous on the unit circle, then
`poissonIntegral g` is harmonic on the open unit disc. -/
theorem harmonicOnNhd_poissonIntegral {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (poissonIntegral g) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  have hAn : AnalyticAt ℂ (herglotzIntegral g) w :=
    analyticOnNhd_herglotzIntegral hg w hw
  have hHarm : InnerProductSpace.HarmonicAt (fun z => (herglotzIntegral g z).re) w :=
    hAn.harmonicAt_re
  have heq : (poissonIntegral g) =ᶠ[𝓝 w] (fun z => (herglotzIntegral g z).re) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact poissonIntegral_eq_re_herglotzIntegral hg
      (by simpa using ball_one_subset_sphere_one_compl hz)
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr hHarm

/-- For `w` in the open disc `ball c R`, the Poisson kernel `poissonKernel c w` is continuous on the
circle `sphere c R`. -/
theorem continuousOn_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hw' : w ∉ sphere c |R| := by
    rw [abs_of_pos hR]
    exact fun h ↦ (mem_ball.1 hw).ne (mem_sphere.1 h)
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  have h := continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw')
  rwa [abs_of_pos hR] at h

/-- **The Poisson kernel has average one.** For `w` in the open disc `ball c R`, the average of
`poissonKernel c w` over the circle `sphere c R` is `1`. -/
theorem circleAverage_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w) c R = 1 := by
  have h := (InnerProductSpace.harmonicContOnCl_const (c := (1 : ℝ))
    (s := ball c R)).circleAverage_poissonKernel_smul hw
  have heq : (poissonKernel c w • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel c w := by
    funext z
    simp
  rwa [heq] at h

/-- The Poisson integral of a constant `c` is `c` at every point of the open unit disc. -/
theorem poissonIntegral_const (c : ℝ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poissonIntegral (fun _ => c) w = c := by
  unfold poissonIntegral
  have heq : (poissonKernel 0 w • fun _ => c) = (c • poissonKernel 0 w) := by
    funext ζ
    simp [smul_eq_mul, mul_comm]
  rw [heq, Real.circleAverage_smul, circleAverage_poissonKernel hw]
  simp

/-- If `g` is continuous on the circle `sphere c R` and `w` is in the open disc `ball c R`, then
`poissonKernel c w • g` is integrable on that circle. -/
theorem circleIntegrable_poissonKernel_smul {g : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hg : ContinuousOn g (sphere c R)) (hw : w ∈ ball c R) :
    CircleIntegrable (poissonKernel c w • g) c R := by
  have heq : (poissonKernel c w • g) = (fun ζ => poissonKernel c w ζ * g ζ) := by
    funext ζ
    simp [smul_eq_mul]
  rw [heq]
  exact ((continuousOn_poissonKernel hw).mul hg).circleIntegrable (pos_of_mem_ball hw).le

/-- If `g` is continuous on the unit circle and `w` is in the open unit disc, then for every real
`c`, `poissonIntegral g w - c` is the average over the unit circle of
`ζ ↦ poissonKernel 0 w ζ * (g ζ - c)`. -/
theorem poissonIntegral_sub_const {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (c : ℝ) :
    poissonIntegral g w - c
      = Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (g ζ - c)) 0 1 := by
  have hconst : poissonIntegral (fun _ => c) w = c := poissonIntegral_const c hw
  have hint1 : CircleIntegrable (poissonKernel 0 w • g) 0 1 :=
    circleIntegrable_poissonKernel_smul hg hw
  have hint2 : CircleIntegrable (poissonKernel 0 w • fun _ => c) 0 1 :=
    circleIntegrable_poissonKernel_smul continuousOn_const hw
  calc poissonIntegral g w - c
      = poissonIntegral g w - poissonIntegral (fun _ => c) w := by rw [hconst]
    _ = Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (g ζ - c)) 0 1 := by
        unfold poissonIntegral
        rw [← Real.circleAverage_sub hint1 hint2]
        apply Real.circleAverage_congr_sphere
        intro ζ _
        simp [Pi.sub_apply, smul_eq_mul, mul_sub]

/-- For `ζ` on the circle `sphere c R` and `w` in the open disc `ball c R`,
`poissonKernel c w ζ ≥ 0`. -/
theorem poissonKernel_nonneg {c w ζ : ℂ} {R : ℝ} (hζ : ζ ∈ sphere c R) (hw : w ∈ ball c R) :
    0 ≤ poissonKernel c w ζ := by
  have h := le_re_herglotzRieszKernel hζ hw
  have hwc : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
  exact (div_nonneg (by linarith) (by linarith [norm_nonneg (w - c)])).trans h

/-- For `ζ` on the circle `sphere c R`,
`poissonKernel c w ζ = (R ^ 2 - ‖w - c‖ ^ 2) / ‖ζ - w‖ ^ 2`. -/
theorem poissonKernel_eq_of_mem_sphere {c w ζ : ℂ} {R : ℝ} (hζ : ζ ∈ sphere c R) :
    poissonKernel c w ζ = (R ^ 2 - ‖w - c‖ ^ 2) / ‖ζ - w‖ ^ 2 := by
  rw [poissonKernel_def, sub_sub_sub_cancel_right, mem_sphere_iff_norm.1 hζ]

private theorem poissonKernel_eq_of_mem_sphere_zero_one {w ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    poissonKernel 0 w ζ = (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 := by
  rw [poissonKernel_eq_of_mem_sphere hζ]
  simp

private theorem norm_smul_sub_of_mem_sphere {r : ℝ} {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ Metric.sphere (0 : ℂ) 1) (hr1 : r ≤ 1) :
    ‖r • ζ₀ - ζ₀‖ = 1 - r := by
  have h : ‖ζ₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hζ₀
  have heq : r • ζ₀ - ζ₀ = (r - 1) • ζ₀ := by rw [sub_smul, one_smul]
  rw [heq, norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : r - 1 ≤ 0)]
  ring

/-- **Localisation of the Poisson kernel.** Let `w` be in the open unit disc, and let `ζ₀` and
`ζ` be on the unit circle with `δ ≤ ‖ζ - ζ₀‖` and `‖w - ζ₀‖ < δ / 2`. Then
`poissonKernel 0 w ζ ≤ 2 ‖w - ζ₀‖ / (δ / 2) ^ 2`. -/
theorem poissonKernel_le_of_norm_sub_ge_of_close_zero_one {w ζ₀ ζ : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hζ₀ : ζ₀ ∈ Metric.sphere (0 : ℂ) 1) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {δ : ℝ} (hfar : δ ≤ ‖ζ - ζ₀‖) (hclose : ‖w - ζ₀‖ < δ / 2) :
    poissonKernel 0 w ζ ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 := by
  rw [poissonKernel_eq_of_mem_sphere_zero_one hζ]
  have hζ₀n : ‖ζ₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hζ₀
  have hwn : ‖w‖ < 1 := by simpa [mem_ball_iff_norm] using hw
  have hnum : 1 - ‖w‖ ^ 2 ≤ 2 * ‖w - ζ₀‖ := by
    have h1 : (1 : ℝ) - ‖w‖ ≤ ‖w - ζ₀‖ := by
      have h := norm_sub_norm_le ζ₀ w
      rw [hζ₀n, norm_sub_rev ζ₀ w] at h
      exact h
    calc 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
      _ ≤ ‖w - ζ₀‖ * 2 :=
          mul_le_mul h1 (by linarith [norm_nonneg w]) (by linarith [norm_nonneg w])
            (norm_nonneg _)
      _ = 2 * ‖w - ζ₀‖ := by ring
  have hgap : ‖ζ - ζ₀‖ ≤ ‖ζ - w‖ + ‖w - ζ₀‖ := by
    have heq : ζ - ζ₀ = (ζ - w) + (w - ζ₀) := by abel
    calc ‖ζ - ζ₀‖ = ‖(ζ - w) + (w - ζ₀)‖ := by rw [heq]
      _ ≤ ‖ζ - w‖ + ‖w - ζ₀‖ := norm_add_le _ _
  have hden : δ / 2 ≤ ‖ζ - w‖ := by linarith [hgap, hfar, hclose]
  have hδpos : 0 < δ := by
    have hnn : (0 : ℝ) ≤ ‖w - ζ₀‖ := norm_nonneg _
    linarith
  have hden2 : (δ / 2) ^ 2 ≤ ‖ζ - w‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ δ / 2) hden 2
  have step1 : (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 ≤ (2 * ‖w - ζ₀‖) / ‖ζ - w‖ ^ 2 := by
    gcongr
  have step2 : (2 * ‖w - ζ₀‖) / ‖ζ - w‖ ^ 2 ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (norm_nonneg _))
      (pow_pos (by linarith) 2) hden2
  exact step1.trans step2

/-- The Poisson extension of `g`: it is `poissonIntegral g z` when `‖z‖ < 1` and `g z`
otherwise. When `g` is continuous on the unit circle, it is harmonic on the open unit disc,
continuous on the closed unit disc and equal to `g` on the circle
(`Complex.dirichletProblem_poissonExtension`). -/
noncomputable def poissonExtension (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then poissonIntegral g z else g z

/-- On the open unit disc, `poissonExtension g` is `poissonIntegral g`. -/
theorem poissonExtension_eq_poissonIntegral_of_mem_ball {g : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    poissonExtension g z = poissonIntegral g z := by
  have hzlt : ‖z‖ < 1 := by simpa [mem_ball_iff_norm] using hz
  simp only [poissonExtension, hzlt, ↓reduceIte]

/-- On the unit circle, `poissonExtension g` is `g`. -/
theorem poissonExtension_eq_of_mem_sphere {g : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    poissonExtension g z = g z := by
  have hzn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hnot : ¬ ‖z‖ < 1 := by rw [hzn]; norm_num
  simp only [poissonExtension, hnot, ↓reduceIte]

/-- If `g` is continuous on the unit circle, `poissonIntegral g` is continuous at every point
of the open unit disc. -/
theorem continuousAt_poissonIntegral {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousAt (poissonIntegral g) w :=
  (harmonicOnNhd_poissonIntegral hg w hw).1.continuousAt

/-- **Boundary continuity of the Poisson extension.** If `g` is continuous on the unit circle
and `ζ₀` lies on it, then `poissonExtension g z` tends to `g ζ₀` as `z` tends to `ζ₀` within the
closed unit disc. -/
theorem tendsto_poissonExtension_nhdsWithin_closedBall {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Filter.Tendsto (poissonExtension g)
      (nhdsWithin ζ₀ (Metric.closedBall (0 : ℂ) 1)) (nhds (g ζ₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hgAt : ContinuousWithinAt g (Metric.sphere (0 : ℂ) 1) ζ₀ := hg ζ₀ hζ₀
  obtain ⟨δ, hδpos, hδ⟩ := (continuousWithinAt_iff.mp hgAt) (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun ζ => g ζ - g ζ₀) (hg.sub continuousOn_const)
  have hBnn : 0 ≤ B := by
    have h := hB ζ₀ hζ₀
    simpa using h
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / (16 * (B + 1))) with hηdef
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have hηpos : 0 < η := by
    apply lt_min (by linarith) (by positivity)
  refine ⟨η, hηpos, ?_⟩
  intro w hwCB hwDist
  have hηleδ : η ≤ δ / 2 := min_le_left _ _
  have hηle3 : η ≤ ε * δ ^ 2 / (16 * (B + 1)) := min_le_right _ _
  have hd : ‖w - ζ₀‖ < η := by
    have hdeq : dist w ζ₀ = ‖w - ζ₀‖ := dist_eq_norm w ζ₀
    rw [hdeq] at hwDist
    exact hwDist
  have hdδ : ‖w - ζ₀‖ < δ / 2 := lt_of_lt_of_le hd hηleδ
  have hw_norm_le : ‖w‖ ≤ 1 := by
    have h := hwCB
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  by_cases hwlt : ‖w‖ < 1
  · have hwball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_iff_norm] using hwlt
    rw [poissonExtension_eq_poissonIntegral_of_mem_ball hwball]
    have hKsmall : 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B < ε / 2 := by
      have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
      have h1 : ‖w - ζ₀‖ < ε * δ ^ 2 / (16 * (B + 1)) := lt_of_lt_of_le hd hηle3
      have hle : 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B
          ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * (B + 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith : B ≤ B + 1)
        apply div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by positivity)
      refine lt_of_le_of_lt hle ?_
      have key : 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * (B + 1)
          = 8 * (‖w - ζ₀‖ * (B + 1)) / δ ^ 2 := by
        field_simp
        ring
      rw [key, div_lt_iff₀ hδ2]
      have h2 : ‖w - ζ₀‖ * (B + 1)
          < (ε * δ ^ 2 / (16 * (B + 1))) * (B + 1) :=
        mul_lt_mul_of_pos_right h1 hB1
      have h3 : 8 * (‖w - ζ₀‖ * (B + 1))
          < 8 * ((ε * δ ^ 2 / (16 * (B + 1))) * (B + 1)) :=
        mul_lt_mul_of_pos_left h2 (by norm_num)
      refine lt_of_lt_of_le h3 ?_
      have h4 : 8 * ((ε * δ ^ 2 / (16 * (B + 1))) * (B + 1)) = (ε / 2) * δ ^ 2 := by
        field_simp
        ring
      rw [h4]
    have hPcont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) 1) :=
      continuousOn_poissonKernel hwball
    have hKnn : (0 : ℝ) ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by positivity)
    have hhcont : ContinuousOn (fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀))
        (Metric.sphere (0 : ℂ) 1) := hPcont.mul (hg.sub continuousOn_const)
    have habsint : CircleIntegrable
        |(fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀))| 0 1 := by
      have hcont : ContinuousOn
          (fun ζ => |(fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀)) ζ|)
          (Metric.sphere (0 : ℂ) 1) := hhcont.abs
      simpa [Pi.abs_def] using hcont.circleIntegrable (show (0 : ℝ) ≤ 1 by norm_num)
    have hbint : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * (ε / 2)
        + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B) 0 1 := by
      have hcont : ContinuousOn (fun ζ => poissonKernel 0 w ζ * (ε / 2)
          + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B) (Metric.sphere (0 : ℂ) 1) :=
        (hPcont.mul continuousOn_const).add continuousOn_const
      exact hcont.circleIntegrable (by norm_num)
    have hpoint : ∀ ζ ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|,
        |(fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀))| ζ
          ≤ poissonKernel 0 w ζ * (ε / 2) + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B := by
      intro ζ hζmem
      have hζ : ζ ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hζmem
      have hPnn : 0 ≤ poissonKernel 0 w ζ := poissonKernel_nonneg hζ hwball
      have hmain : |poissonKernel 0 w ζ * (g ζ - g ζ₀)|
          ≤ poissonKernel 0 w ζ * (ε / 2) + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B := by
        rw [abs_mul, abs_of_nonneg hPnn]
        by_cases hnear : dist ζ ζ₀ < δ
        · have hgnear : dist (g ζ) (g ζ₀) < ε / 2 := hδ hζ hnear
          have habsnear : |g ζ - g ζ₀| < ε / 2 := by
            rw [← Real.dist_eq]; exact hgnear
          calc poissonKernel 0 w ζ * |g ζ - g ζ₀|
              ≤ poissonKernel 0 w ζ * (ε / 2) :=
                mul_le_mul_of_nonneg_left habsnear.le hPnn
            _ ≤ poissonKernel 0 w ζ * (ε / 2)
                + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B :=
                le_add_of_nonneg_right (mul_nonneg hKnn hBnn)
        · have hfarNorm : δ ≤ ‖ζ - ζ₀‖ := by
            have hle : δ ≤ dist ζ ζ₀ := le_of_not_gt hnear
            rwa [dist_eq_norm] at hle
          have hPle : poissonKernel 0 w ζ ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 :=
            poissonKernel_le_of_norm_sub_ge_of_close_zero_one hwball hζ₀ hζ hfarNorm hdδ
          have hBle : |g ζ - g ζ₀| ≤ B := by
            have h := hB ζ hζ
            simpa [Real.norm_eq_abs] using h
          calc poissonKernel 0 w ζ * |g ζ - g ζ₀|
              ≤ 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B :=
                mul_le_mul hPle hBle (abs_nonneg _) hKnn
            _ ≤ poissonKernel 0 w ζ * (ε / 2)
                + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B :=
                le_add_of_nonneg_left (mul_nonneg hPnn (by linarith : (0 : ℝ) ≤ ε / 2))
      simpa [Pi.abs_apply] using hmain
    have hintPε : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * (ε / 2)) 0 1 :=
      (hPcont.mul continuousOn_const).circleIntegrable (by norm_num)
    have hintConst : CircleIntegrable
        (fun _ : ℂ => 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B) 0 1 :=
      circleIntegrable_const _ 0 1
    have havg : Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (ε / 2)
        + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B) 0 1
        = ε / 2 + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B := by
      rw [Real.circleAverage_fun_add hintPε hintConst]
      have hfirst : Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (ε / 2)) 0 1
          = ε / 2 := by
        have heq : (fun ζ => poissonKernel 0 w ζ * (ε / 2))
            = ((ε / 2) • poissonKernel 0 w) := by
          funext ζ
          simp [Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [heq, Real.circleAverage_smul, circleAverage_poissonKernel hwball]
        simp [smul_eq_mul]
      rw [hfirst, Real.circleAverage_const]
    calc dist (poissonIntegral g w) (g ζ₀)
        = |poissonIntegral g w - g ζ₀| := Real.dist_eq _ _
      _ = |Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀)) 0 1| := by
          rw [poissonIntegral_sub_const hg hwball (g ζ₀)]
      _ ≤ Real.circleAverage |(fun ζ => poissonKernel 0 w ζ * (g ζ - g ζ₀))| 0 1 :=
          Real.abs_circleAverage_le_circleAverage_abs
      _ ≤ Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (ε / 2)
            + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B) 0 1 :=
          Real.circleAverage_mono habsint hbint hpoint
      _ = ε / 2 + 2 * ‖w - ζ₀‖ / (δ / 2) ^ 2 * B := havg
      _ < ε := by linarith [hKsmall]
  · have hwnorm : ‖w‖ = 1 := le_antisymm hw_norm_le (le_of_not_gt hwlt)
    have hwsphere : w ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_iff_norm, sub_zero]
      exact hwnorm
    rw [poissonExtension_eq_of_mem_sphere hwsphere]
    have hwnear : dist w ζ₀ < δ := by
      have hlt : dist w ζ₀ < δ / 2 := lt_of_lt_of_le hwDist hηleδ
      linarith
    have hgnear : dist (g w) (g ζ₀) < ε / 2 := hδ hwsphere hwnear
    linarith

/-- **Continuity of the Poisson extension.** If `g` is continuous on the unit circle, then
`poissonExtension g` is continuous on the closed unit disc. -/
theorem continuousOn_poissonExtension {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (poissonExtension g) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hzCB
  by_cases hzlt : ‖z‖ < 1
  · have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_iff_norm] using hzlt
    have hcontP : ContinuousAt (poissonIntegral g) z :=
      continuousAt_poissonIntegral hg hzball
    have heq : (poissonIntegral g) =ᶠ[𝓝 z] (poissonExtension g) := by
      filter_upwards [isOpen_ball.mem_nhds hzball] with y hy
      exact (poissonExtension_eq_poissonIntegral_of_mem_ball hy).symm
    exact (hcontP.congr heq).continuousWithinAt
  · have hznorm_le : ‖z‖ ≤ 1 := by
      have h := hzCB
      simp only [Metric.mem_closedBall, dist_zero_right] at h
      exact h
    have hznorm : ‖z‖ = 1 := le_antisymm hznorm_le (le_of_not_gt hzlt)
    have hzsphere : z ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_iff_norm, sub_zero]
      exact hznorm
    have hlim : Filter.Tendsto (poissonExtension g)
        (nhdsWithin z (Metric.closedBall (0 : ℂ) 1)) (nhds (g z)) :=
      tendsto_poissonExtension_nhdsWithin_closedBall hg hzsphere
    have hval : poissonExtension g z = g z :=
      poissonExtension_eq_of_mem_sphere hzsphere
    simpa [ContinuousWithinAt, hval] using hlim

/-- **Localisation of the Poisson kernel along a radius.** Let `ζ₀` and `ζ` be on the unit
circle with `δ ≤ ‖ζ - ζ₀‖`, and let `0 ≤ r < 1` with `1 - r < δ / 2`. Then
`poissonKernel 0 (r • ζ₀) ζ ≤ 2 (1 - r) / (δ / 2) ^ 2`. -/
theorem poissonKernel_le_of_norm_sub_ge_zero_one {r : ℝ} {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {δ : ℝ}
    (hfar : δ ≤ ‖ζ - ζ₀‖) (hrclose : 1 - r < δ / 2) :
    poissonKernel 0 (r • ζ₀) ζ ≤ 2 * (1 - r) / (δ / 2) ^ 2 := by
  have hd : ‖r • ζ₀ - ζ₀‖ = 1 - r := norm_smul_sub_of_mem_sphere hζ₀ hr1.le
  have hw : r • ζ₀ ∈ ball (0 : ℂ) 1 := by
    have h : ‖ζ₀‖ = 1 := by simpa using hζ₀
    rw [mem_ball_zero_iff, norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  rw [← hd]
  exact poissonKernel_le_of_norm_sub_ge_of_close_zero_one hw hζ₀ hζ hfar (hd ▸ hrclose)

/-- **Radial limits of the Poisson integral.** If `g` is continuous on the unit circle and `ζ₀`
lies on it, then `poissonIntegral g (r • ζ₀)` tends to `g ζ₀` as the real number `r` tends to `1`
from below. -/
theorem tendsto_poissonIntegral_radial {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ poissonIntegral g (r • ζ₀)) (𝓝[<] 1) (𝓝 (g ζ₀)) := by
  have hζ₀n : ‖ζ₀‖ = 1 := by simpa using hζ₀
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] 1, r • ζ₀ ∈ ball (0 : ℂ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [mem_ball_zero_iff, norm_smul, hζ₀n, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have hmap : Tendsto (fun r : ℝ ↦ r • ζ₀) (𝓝[<] 1) (𝓝[closedBall 0 1] ζ₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnear.mono fun r hr ↦ ball_subset_closedBall hr⟩
    have h : Tendsto (fun r : ℝ ↦ r • ζ₀) (𝓝 1) (𝓝 ((1 : ℝ) • ζ₀)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ((tendsto_poissonExtension_nhdsWithin_closedBall hg hζ₀).comp hmap).congr' ?_
  filter_upwards [hnear] with r hr
  exact poissonExtension_eq_poissonIntegral_of_mem_ball hr

/-- **The Poisson extension is harmonic.** If `g` is continuous on the unit circle, then
`poissonExtension g` is harmonic on the open unit disc. -/
theorem harmonicOnNhd_poissonExtension {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (poissonExtension g) (ball (0 : ℂ) 1) := by
  intro w hw
  have heq : poissonExtension g =ᶠ[𝓝 w] poissonIntegral g := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact poissonExtension_eq_poissonIntegral_of_mem_ball hz
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr (harmonicOnNhd_poissonIntegral hg w hw)

/-- **Dirichlet problem on the unit disc.** If `g` is continuous on the unit circle, then
`poissonExtension g` is harmonic on the open unit disc, continuous on the closed unit disc, and
equal to `g` on the unit circle. -/
theorem dirichletProblem_poissonExtension {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (poissonExtension g) (ball (0 : ℂ) 1) ∧
      ContinuousOn (poissonExtension g) (closedBall (0 : ℂ) 1) ∧
      EqOn (poissonExtension g) g (sphere (0 : ℂ) 1) :=
  ⟨harmonicOnNhd_poissonExtension hg, continuousOn_poissonExtension hg,
    fun _ hz ↦ poissonExtension_eq_of_mem_sphere hz⟩

/-- The function `ζ ↦ u (c + R • ζ)`: the values of `u` on the circle of centre `c` and radius `R`,
read on the unit circle. -/
noncomputable def discBoundaryData (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (ζ : ℂ) : ℝ :=
  u (c + R • ζ)

/-- The Herglotz integral for the disc of centre `c` and radius `R`: `herglotzIntegral` of
`discBoundaryData u c R`, evaluated at `R⁻¹ • (w - c)`. -/
noncomputable def discHerglotzIntegral (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  herglotzIntegral (discBoundaryData u c R) (R⁻¹ • (w - c))

/-- The Poisson integral for the disc of centre `c` and radius `R`: `poissonIntegral` of
`discBoundaryData u c R`, evaluated at `R⁻¹ • (w - c)`. -/
noncomputable def discPoissonIntegral (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  poissonIntegral (discBoundaryData u c R) (R⁻¹ • (w - c))

/-- The Poisson extension of `u` for the disc of centre `c` and radius `R`: `poissonExtension`
of `discBoundaryData u c R`, evaluated at `R⁻¹ • (w - c)`. When `R > 0` and `u` is continuous on
the boundary circle, it is harmonic on the open disc, continuous on the closed disc and equal to `u`
on the circle (`Complex.dirichletProblem_discPoissonExtension`). -/
noncomputable def discPoissonExtension (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  poissonExtension (discBoundaryData u c R) (R⁻¹ • (w - c))

private theorem scaled_mem_ball_one {c : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.ball c R) :
    R⁻¹ • (w - c) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  rw [Metric.mem_ball, dist_eq_norm] at hw
  calc R⁻¹ * ‖w - c‖
      < R⁻¹ * R := mul_lt_mul_of_pos_left hw (inv_pos.mpr hR)
    _ = 1 := inv_mul_cancel₀ hR.ne'

private theorem scaled_mem_closedBall_one {c : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.closedBall c R) :
    R⁻¹ • (w - c) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  calc R⁻¹ * ‖w - c‖
      ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hw (inv_pos.mpr hR).le
    _ = 1 := inv_mul_cancel₀ hR.ne'

private theorem scaled_mem_sphere_one {c : ℂ} {R : ℝ} (hR : 0 < R) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere c R) :
    R⁻¹ • (ζ - c) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  rw [Metric.mem_sphere, dist_eq_norm] at hζ
  rw [hζ, inv_mul_cancel₀ hR.ne']

/-- If `R > 0` and `u` is continuous on the circle of centre `c` and radius `R`, then
`discBoundaryData u c R` is continuous on the unit circle. -/
theorem continuousOn_discBoundaryData {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    ContinuousOn (discBoundaryData u c R) (Metric.sphere (0 : ℂ) 1) := by
  have hmap : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      c + R • ζ ∈ Metric.sphere c R := by
    intro ζ hζ
    have hζn : ‖ζ‖ = 1 := by
      have h := hζ
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact h
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      hζn, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hcont : Continuous fun ζ : ℂ => c + R • ζ := by
    fun_prop
  exact hu.comp hcont.continuousOn hmap

private theorem analyticAt_scaled (c : ℂ) (R : ℝ) (w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (R : ℝ)⁻¹ • (z - c)) w := by
  have hfun : (fun z : ℂ => (R : ℝ)⁻¹ • (z - c)) =
      fun z : ℂ => ((R : ℂ)⁻¹) * (z - c) := by
    funext z
    simp
  rw [hfun]
  exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)

/-- If `R > 0` and `u` is continuous on the circle of centre `c` and radius `R`, then
`discHerglotzIntegral u c R` is analytic on the open disc of centre `c` and radius `R`. -/
theorem analyticOnNhd_discHerglotzIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    AnalyticOnNhd ℂ (discHerglotzIntegral u c R) (Metric.ball c R) := by
  intro w hw
  have hunit : AnalyticAt ℂ
      (herglotzIntegral (discBoundaryData u c R)) (R⁻¹ • (w - c)) :=
    analyticOnNhd_herglotzIntegral
      (continuousOn_discBoundaryData hR hu) _ (scaled_mem_ball_one hR hw)
  exact hunit.comp (f := fun z : ℂ => (R : ℝ)⁻¹ • (z - c))
    (analyticAt_scaled c R w)

/-- If `R > 0` and `u` is continuous on the circle of centre `c` and radius `R`, then on the open
disc `discPoissonIntegral u c R` is the real part of `discHerglotzIntegral u c R`. -/
theorem discPoissonIntegral_eq_re_discHerglotzIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) {w : ℂ}
    (hw : w ∈ Metric.ball c R) :
    discPoissonIntegral u c R w = (discHerglotzIntegral u c R w).re := by
  have hw' : R⁻¹ • (w - c) ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| :=
    ball_one_subset_sphere_one_compl (scaled_mem_ball_one hR hw)
  exact poissonIntegral_eq_re_herglotzIntegral
    (continuousOn_discBoundaryData hR hu) (by simpa using hw')

/-- If `R > 0` and `u` is continuous on the circle of centre `c` and radius `R`, then
`discPoissonIntegral u c R` is harmonic on the open disc of centre `c` and radius `R`. -/
theorem harmonicOnNhd_discPoissonIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    InnerProductSpace.HarmonicOnNhd (discPoissonIntegral u c R) (Metric.ball c R) := by
  intro w hw
  have hAn : AnalyticAt ℂ (discHerglotzIntegral u c R) w :=
    analyticOnNhd_discHerglotzIntegral hR hu w hw
  have hHarm : InnerProductSpace.HarmonicAt
      (fun z => (discHerglotzIntegral u c R z).re) w :=
    hAn.harmonicAt_re
  have heq : discPoissonIntegral u c R =ᶠ[𝓝 w]
      (fun z => (discHerglotzIntegral u c R z).re) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    exact discPoissonIntegral_eq_re_discHerglotzIntegral hR hu hz
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr hHarm

/-- If `R > 0`, then on the open disc of centre `c` and radius `R`, `discPoissonExtension u c R`
is `discPoissonIntegral u c R`. -/
theorem discPoissonExtension_eq_discPoissonIntegral_of_mem_ball
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.ball c R) :
    discPoissonExtension u c R w = discPoissonIntegral u c R w := by
  unfold discPoissonExtension discPoissonIntegral
  exact poissonExtension_eq_poissonIntegral_of_mem_ball
    (scaled_mem_ball_one hR hw)

/-- If `R > 0` and `u` is continuous on the circle of centre `c` and radius `R`, then
`discPoissonExtension u c R` is harmonic on the open disc of centre `c` and radius `R`. -/
theorem harmonicOnNhd_discPoissonExtension {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    InnerProductSpace.HarmonicOnNhd (discPoissonExtension u c R)
      (Metric.ball c R) := by
  intro w hw
  have heq : discPoissonExtension u c R =ᶠ[𝓝 w] discPoissonIntegral u c R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    exact discPoissonExtension_eq_discPoissonIntegral_of_mem_ball hR hz
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr
    (harmonicOnNhd_discPoissonIntegral hR hu w hw)

/-- **Continuity of the Poisson extension on a disc.** If `R > 0` and `u` is continuous on the
circle of centre `c` and radius `R`, then `discPoissonExtension u c R` is continuous on the closed
disc. -/
theorem continuousOn_discPoissonExtension
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    ContinuousOn (discPoissonExtension u c R)
      (Metric.closedBall c R) := by
  have hunit : ContinuousOn
      (poissonExtension (discBoundaryData u c R))
      (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_poissonExtension
      (continuousOn_discBoundaryData hR hu)
  have haffine : Continuous fun w : ℂ => (R : ℝ)⁻¹ • (w - c) := by
    fun_prop
  have hmaps : Set.MapsTo
      (fun w : ℂ => (R : ℝ)⁻¹ • (w - c))
      (Metric.closedBall c R) (Metric.closedBall (0 : ℂ) 1) :=
    fun w hw => scaled_mem_closedBall_one hR hw
  exact hunit.comp haffine.continuousOn hmaps

/-- If `R > 0`, then on the circle of centre `c` and radius `R`, `discPoissonExtension u c R`
is `u`. -/
theorem discPoissonExtension_eq_of_mem_sphere
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere c R) :
    discPoissonExtension u c R ζ = u ζ := by
  have hscale : R • ((R : ℝ)⁻¹ • (ζ - c)) = ζ - c := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hdata : discBoundaryData u c R ((R : ℝ)⁻¹ • (ζ - c)) = u ζ := by
    unfold discBoundaryData
    rw [hscale, add_sub_cancel]
  unfold discPoissonExtension
  rw [poissonExtension_eq_of_mem_sphere (scaled_mem_sphere_one hR hζ),
    hdata]

/-- **Dirichlet problem on a disc.** If `R > 0` and `u` is continuous on the circle of centre `c`
and radius `R`, then `discPoissonExtension u c R` is harmonic on the open disc, continuous on the
closed disc, and equal to `u` on the circle. -/
theorem dirichletProblem_discPoissonExtension {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (sphere c R)) :
    InnerProductSpace.HarmonicOnNhd (discPoissonExtension u c R) (ball c R) ∧
      ContinuousOn (discPoissonExtension u c R) (closedBall c R) ∧
      EqOn (discPoissonExtension u c R) u (sphere c R) :=
  ⟨harmonicOnNhd_discPoissonExtension hR hu, continuousOn_discPoissonExtension hR hu,
    fun _ hζ ↦ discPoissonExtension_eq_of_mem_sphere hR hζ⟩

private theorem poissonKernel_add_smul_add_smul {c w' ζ : ℂ} {R : ℝ} (hR : R ≠ 0) :
    poissonKernel c (c + R • w') (c + R • ζ) = poissonKernel 0 w' ζ := by
  have h : ‖R‖ ^ 2 ≠ 0 := by positivity
  simp only [poissonKernel_def, add_sub_cancel_left, sub_zero, ← smul_sub, norm_smul, mul_pow]
  rw [← mul_sub, mul_div_mul_left _ _ h]

private theorem poissonKernel_add_smul {c w ζ : ℂ} {R : ℝ} (hR : R ≠ 0) :
    poissonKernel c w (c + R • ζ) = poissonKernel 0 (R⁻¹ • (w - c)) ζ := by
  conv_lhs => rw [show w = c + R • (R⁻¹ • (w - c)) by
    rw [smul_smul, mul_inv_cancel₀ hR, one_smul]; ring]
  exact poissonKernel_add_smul_add_smul hR

/-- For `R > 0`, `discPoissonIntegral u c R w` is the average over the circle of centre `c` and
radius `R` of `poissonKernel c w • u`, as in Mathlib's Poisson integral formula. -/
theorem discPoissonIntegral_eq_circleAverage_poissonKernel_smul {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) :
    discPoissonIntegral u c R w = Real.circleAverage (poissonKernel c w • u) c R := by
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  unfold discPoissonIntegral poissonIntegral discBoundaryData
  congr 1
  funext ζ
  have e : (R : ℂ) * ζ + c = c + R • ζ := by rw [Complex.real_smul]; ring
  simp only [smul_eq_mul, Pi.mul_apply]
  rw [e]
  rw [poissonKernel_add_smul hR.ne']

end Complex
