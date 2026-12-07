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

For a real function `u` that is continuous on the circle of centre `c` and radius `R > 0`, this
file constructs a function on the closed disc that is harmonic inside, continuous up to the
boundary and equal to `u` on the circle, using the Poisson integral built from Mathlib's
`poissonKernel`.

The Poisson integral `Complex.poissonIntegral u c R w` is the average of `poissonKernel c w • u`
over the circle `sphere c R`, the right-hand side of Mathlib's Poisson formula
`InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul`. Off the circle it is the
real part of the Herglotz integral `Complex.herglotzIntegral u c R`, which is analytic there by
Mathlib's `analyticOnNhd_circleAverage_herglotzRieszKernel_smul`, so the Poisson integral is
harmonic off the circle. On the circle `sphere c R` the kernel `poissonKernel c w` is nonnegative
for `w ∈ ball c R` (from Mathlib's lower bound `le_re_herglotzRieszKernel`) and has average `1`
(Mathlib's representation formula applied to the constant `1`), and it is uniformly small away
from a boundary point `ζ₀` at points close to `ζ₀`. From these approximate-identity properties,
the Poisson extension tends to `u ζ₀` at a boundary point `ζ₀` within the closed disc, and the
Poisson integral tends to `u ζ₀` along the radius. The boundary limit is proved on the unit disc
and transferred to any disc by the affine change of variables `ζ ↦ c + R • ζ`.

## Main definitions

* `Complex.poissonIntegral u c R`, `Complex.herglotzIntegral u c R`: the Poisson and Herglotz
  integrals of boundary data `u` on the circle of centre `c` and radius `R`.
* `Complex.poissonExtension u c R`: the Poisson integral inside the open disc `ball c R` and `u`
  elsewhere.

## Main results

* `Complex.harmonicOnNhd_poissonIntegral`: the Poisson integral of circle-integrable data is
  harmonic off the circle; `Complex.analyticOnNhd_herglotzIntegral` and
  `Complex.poissonIntegral_eq_re_herglotzIntegral` show it is the real part of an analytic
  function there.
* `poissonKernel_nonneg`, `circleAverage_poissonKernel`: on any disc the kernel is nonnegative
  and has average `1`.
* `Complex.tendsto_poissonExtension_nhdsWithin_closedBall`,
  `Complex.tendsto_poissonIntegral_radial`: boundary limits equal the boundary data.
* `Complex.dirichletProblem_poissonExtension`: **Dirichlet problem on a disc**: for `R > 0`,
  `Complex.poissonExtension u c R` is harmonic on the open disc and continuous on its closure
  (`InnerProductSpace.HarmonicContOnCl`), and equal to `u` on the circle.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4, Section 6 (Poisson's formula and
  Schwarz's theorem).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Set Filter Topology

/-! ### The Poisson kernel on a circle -/

private theorem notMem_sphere_abs_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    w ∉ sphere c |R| := by
  rw [abs_of_pos (pos_of_mem_ball hw)]
  exact fun h ↦ (mem_ball.1 hw).ne (mem_sphere.1 h)

/-- For `w` off the circle `sphere c |R|`, the Poisson kernel `poissonKernel c w` is continuous on
that circle. -/
theorem continuousOn_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∉ sphere c |R|) :
    ContinuousOn (poissonKernel c w) (sphere c |R|) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)

private theorem continuousOn_poissonKernel_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  have h := continuousOn_poissonKernel (notMem_sphere_abs_of_mem_ball hw)
  rwa [abs_of_pos (pos_of_mem_ball hw)] at h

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

/-- If `g` is continuous on the circle `sphere c |R|` and `w` is not on it, then
`poissonKernel c w • g` is integrable on that circle. -/
theorem circleIntegrable_poissonKernel_smul {g : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hg : ContinuousOn g (sphere c |R|)) (hw : w ∉ sphere c |R|) :
    CircleIntegrable (poissonKernel c w • g) c R :=
  ((continuousOn_poissonKernel hw).mul hg).circleIntegrable'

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

namespace Complex

/-! ### The Poisson and Herglotz integrals -/

/-- The Poisson integral of `u : ℂ → ℝ` over the circle of centre `c` and radius `R`, at `w`: the
average over that circle of `poissonKernel c w • u`. Only the values of `u` on the circle
matter. -/
noncomputable def poissonIntegral (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel c w • u) c R

/-- The Herglotz integral of `u : ℂ → ℝ` over the circle of centre `c` and radius `R`, at `w`: the
average over that circle of `herglotzRieszKernel c w ζ • (u ζ : ℂ)`. If `u` is integrable on the
circle, then off the circle its real part is `poissonIntegral u c R w`
(`Complex.poissonIntegral_eq_re_herglotzIntegral`). -/
noncomputable def herglotzIntegral (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ζ => herglotzRieszKernel c w ζ • (u ζ : ℂ)) c R

/-- The Poisson extension of `u` for the disc of centre `c` and radius `R`: it is
`poissonIntegral u c R w` when `‖w - c‖ < R` and `u w` otherwise. When `R > 0` and `u` is
continuous on the circle, it is harmonic on the open disc, continuous on the closed disc and equal
to `u` on the circle (`Complex.dirichletProblem_poissonExtension`). -/
noncomputable def poissonExtension (u : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  if ‖w - c‖ < R then poissonIntegral u c R w else u w

private theorem circleIntegrable_comp_add {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) : CircleIntegrable (fun z => u (z + c)) 0 R := by
  have h : (fun θ : ℝ => u (circleMap 0 R θ + c)) = fun θ => u (circleMap c R θ) := by
    funext θ
    simp only [circleMap, zero_add]
    ring_nf
  change IntervalIntegrable (fun θ : ℝ => u (circleMap 0 R θ + c)) _ 0 (2 * Real.pi)
  rw [h]
  exact hu

private theorem circleIntegrable_ofReal {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hg : CircleIntegrable g c R) : CircleIntegrable (fun ζ => (g ζ : ℂ)) c R := by
  simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
  exact ofRealCLM.integrable_comp hg

private theorem notMem_sphere_zero_sub {c w : ℂ} {R : ℝ} (hw : w ∉ sphere c |R|) :
    w - c ∉ sphere (0 : ℂ) |R| := by
  simpa [mem_sphere_iff_norm] using hw

private theorem poissonIntegral_eq_zero {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} :
    poissonIntegral u c R w = poissonIntegral (fun z => u (z + c)) 0 R (w - c) := by
  unfold poissonIntegral
  rw [← Real.circleAverage_map_add_const (c := c)]
  congr 1
  funext z
  simp [poissonKernel_def]

private theorem herglotzIntegral_eq_zero {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} :
    herglotzIntegral u c R w = herglotzIntegral (fun z => u (z + c)) 0 R (w - c) := by
  unfold herglotzIntegral
  rw [← Real.circleAverage_map_add_const (c := c)]
  congr 1
  funext z
  rw [herglotzRieszKernel_add_const]

/-- If `u` is integrable on the circle `sphere c R` and `w` is not on the circle, then
`poissonIntegral u c R w` is the real part of `herglotzIntegral u c R w`. -/
theorem poissonIntegral_eq_re_herglotzIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) {w : ℂ} (hw : w ∉ sphere c |R|) :
    poissonIntegral u c R w = (herglotzIntegral u c R w).re := by
  rw [poissonIntegral_eq_zero, herglotzIntegral_eq_zero]
  unfold poissonIntegral herglotzIntegral
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (re_circleAverage_herglotzRieszKernel_smul (circleIntegrable_comp_add hu)
    (notMem_sphere_zero_sub hw)).symm

/-- If `u` is integrable on the circle `sphere c R`, then `herglotzIntegral u c R` is analytic off
the circle. -/
theorem analyticOnNhd_herglotzIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) :
    AnalyticOnNhd ℂ (herglotzIntegral u c R) (sphere c |R|)ᶜ := by
  have h := analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (circleIntegrable_ofReal (circleIntegrable_comp_add hu))
  have hfun : herglotzIntegral u c R =
      fun w => herglotzIntegral (fun z => u (z + c)) 0 R (w - c) := by
    funext w
    exact herglotzIntegral_eq_zero
  intro w hw
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - c) w := by fun_prop
  rw [hfun]
  exact AnalyticAt.comp (f := fun z : ℂ => z - c) (x := w) (h (w - c) (notMem_sphere_zero_sub hw))
    hsub

/-- **The Poisson integral is harmonic.** If `u` is integrable on the circle `sphere c R`, then
`poissonIntegral u c R` is harmonic off the circle. -/
theorem harmonicOnNhd_poissonIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) :
    InnerProductSpace.HarmonicOnNhd (poissonIntegral u c R) (sphere c |R|)ᶜ := by
  intro w hw
  have hHarm : InnerProductSpace.HarmonicAt (fun z => (herglotzIntegral u c R z).re) w :=
    (analyticOnNhd_herglotzIntegral hu w hw).harmonicAt_re
  have heq : poissonIntegral u c R =ᶠ[𝓝 w] fun z => (herglotzIntegral u c R z).re := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hw] with z hz
    exact poissonIntegral_eq_re_herglotzIntegral hu hz
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr hHarm

/-- If `u` is integrable on the circle `sphere c R`, then `poissonIntegral u c R` is continuous at
every point off the circle. -/
theorem continuousAt_poissonIntegral {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) {w : ℂ} (hw : w ∉ sphere c |R|) :
    ContinuousAt (poissonIntegral u c R) w :=
  (harmonicOnNhd_poissonIntegral hu w hw).1.continuousAt

/-- The Poisson integral of a constant `a` over the circle `sphere c R` is `a` at every point of
the open disc `ball c R`. -/
theorem poissonIntegral_const (a : ℝ) {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    poissonIntegral (fun _ => a) c R w = a := by
  unfold poissonIntegral
  have heq : (poissonKernel c w • fun _ => a) = (a • poissonKernel c w) := by
    funext ζ
    simp [smul_eq_mul, mul_comm]
  rw [heq, Real.circleAverage_smul, circleAverage_poissonKernel hw]
  simp

/-- If `u` is continuous on the circle `sphere c R` and `w` is in the open disc `ball c R`, then for
every real `a`, `poissonIntegral u c R w - a` is the average over the circle of
`ζ ↦ poissonKernel c w ζ * (u ζ - a)`. -/
theorem poissonIntegral_sub_const {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hu : ContinuousOn u (sphere c R)) (hw : w ∈ ball c R) (a : ℝ) :
    poissonIntegral u c R w - a
      = Real.circleAverage (fun ζ => poissonKernel c w ζ * (u ζ - a)) c R := by
  have hR : |R| = R := abs_of_pos (pos_of_mem_ball hw)
  have hw' := notMem_sphere_abs_of_mem_ball hw
  have hint1 : CircleIntegrable (poissonKernel c w • u) c R :=
    circleIntegrable_poissonKernel_smul (by rwa [hR]) hw'
  have hint2 : CircleIntegrable (poissonKernel c w • fun _ => a) c R :=
    circleIntegrable_poissonKernel_smul continuousOn_const hw'
  calc poissonIntegral u c R w - a
      = poissonIntegral u c R w - poissonIntegral (fun _ => a) c R w := by
        rw [poissonIntegral_const a hw]
    _ = Real.circleAverage (fun ζ => poissonKernel c w ζ * (u ζ - a)) c R := by
        unfold poissonIntegral
        rw [← Real.circleAverage_sub hint1 hint2]
        apply Real.circleAverage_congr_sphere
        intro ζ _
        simp [Pi.sub_apply, smul_eq_mul, mul_sub]

/-! ### The Poisson extension -/

/-- On the open disc `ball c R`, `poissonExtension u c R` is `poissonIntegral u c R`. -/
theorem poissonExtension_eq_poissonIntegral_of_mem_ball {u : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hz : z ∈ ball c R) : poissonExtension u c R z = poissonIntegral u c R z := by
  have hz' : ‖z - c‖ < R := mem_ball_iff_norm.1 hz
  simp only [poissonExtension, hz', ↓reduceIte]

/-- On the circle `sphere c R`, `poissonExtension u c R` is `u`. -/
theorem poissonExtension_eq_of_mem_sphere {u : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hz : z ∈ sphere c R) : poissonExtension u c R z = u z := by
  have hz' : ¬ ‖z - c‖ < R := by
    rw [mem_sphere_iff_norm.1 hz]
    exact lt_irrefl R
  simp only [poissonExtension, hz', ↓reduceIte]

/-- **The Poisson extension is harmonic.** If `u` is integrable on the circle `sphere c R`, then
`poissonExtension u c R` is harmonic on the open disc `ball c R`. -/
theorem harmonicOnNhd_poissonExtension {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : CircleIntegrable u c R) :
    InnerProductSpace.HarmonicOnNhd (poissonExtension u c R) (ball c R) := by
  intro w hw
  have heq : poissonExtension u c R =ᶠ[𝓝 w] poissonIntegral u c R := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact poissonExtension_eq_poissonIntegral_of_mem_ball hz
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr
    (harmonicOnNhd_poissonIntegral hu w (notMem_sphere_abs_of_mem_ball hw))

/-! ### Boundary values on the unit disc -/

private theorem poissonKernel_eq_of_mem_sphere_zero_one {w ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    poissonKernel 0 w ζ = (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 := by
  rw [poissonKernel_eq_of_mem_sphere hζ]
  simp

/-- **Localisation of the Poisson kernel.** Let `w` be in the open unit disc, and let `ζ₀` and
`ζ` be on the unit circle with `δ ≤ ‖ζ - ζ₀‖` and `‖w - ζ₀‖ < δ / 2`. Then
`poissonKernel 0 w ζ ≤ 2 ‖w - ζ₀‖ / (δ / 2) ^ 2`. -/
private theorem poissonKernel_le_of_norm_sub_ge_of_close_zero_one {w ζ₀ ζ : ℂ}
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

private theorem tendsto_poissonExtension_zero_one {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Filter.Tendsto (poissonExtension g 0 1)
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
      continuousOn_poissonKernel_of_mem_ball hwball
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
    calc dist (poissonIntegral g 0 1 w) (g ζ₀)
        = |poissonIntegral g 0 1 w - g ζ₀| := Real.dist_eq _ _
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

/-! ### Boundary values on a disc -/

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

private theorem continuousOn_rescale {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (Metric.sphere c R)) :
    ContinuousOn (fun ζ => u (c + R • ζ)) (Metric.sphere (0 : ℂ) 1) := by
  have hmap : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, c + R • ζ ∈ Metric.sphere c R := by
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

private theorem poissonIntegral_eq_zero_one {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hR : R ≠ 0) :
    poissonIntegral u c R w = poissonIntegral (fun ζ => u (c + R • ζ)) 0 1 (R⁻¹ • (w - c)) := by
  rw [show poissonIntegral u c R w = Real.circleAverage (poissonKernel c w • u) c R from rfl,
    Real.circleAverage_eq_circleAverage_zero_one]
  unfold poissonIntegral
  congr 1
  funext ζ
  have e : (R : ℂ) * ζ + c = c + R • ζ := by rw [Complex.real_smul]; ring
  simp only [smul_eq_mul, Pi.mul_apply]
  rw [e, poissonKernel_add_smul hR]

private theorem poissonExtension_eq_zero_one {u : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hR : 0 < R) :
    poissonExtension u c R w =
      poissonExtension (fun ζ => u (c + R • ζ)) 0 1 (R⁻¹ • (w - c)) := by
  have hiff : ‖R⁻¹ • (w - c) - 0‖ < 1 ↔ ‖w - c‖ < R := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR,
      mul_one]
  unfold poissonExtension
  by_cases h : ‖w - c‖ < R
  · simp only [h, hiff.2 h, ↓reduceIte, poissonIntegral_eq_zero_one hR.ne']
  · simp only [h, mt hiff.1 h, ↓reduceIte]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- **Boundary continuity of the Poisson extension.** If `R > 0`, `u` is continuous on the circle
`sphere c R` and `ζ₀` lies on it, then `poissonExtension u c R z` tends to `u ζ₀` as `z` tends to
`ζ₀` within the closed disc `closedBall c R`. -/
theorem tendsto_poissonExtension_nhdsWithin_closedBall {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (sphere c R)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere c R) :
    Tendsto (poissonExtension u c R) (𝓝[closedBall c R] ζ₀) (𝓝 (u ζ₀)) := by
  have hunit := tendsto_poissonExtension_zero_one (continuousOn_rescale hR hu)
    (scaled_mem_sphere_one hR hζ₀)
  have hA : Continuous fun w : ℂ => R⁻¹ • (w - c) := by fun_prop
  have hmap : Tendsto (fun w : ℂ => R⁻¹ • (w - c)) (𝓝[closedBall c R] ζ₀)
      (𝓝[closedBall 0 1] (R⁻¹ • (ζ₀ - c))) :=
    hA.continuousWithinAt.tendsto_nhdsWithin fun w hw => scaled_mem_closedBall_one hR hw
  have hfun : poissonExtension u c R =
      poissonExtension (fun ζ => u (c + R • ζ)) 0 1 ∘ fun w : ℂ => R⁻¹ • (w - c) := by
    funext w
    exact poissonExtension_eq_zero_one hR
  rw [hfun]
  convert hunit.comp hmap using 2
  show u ζ₀ = u (c + R • R⁻¹ • (ζ₀ - c))
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- **Continuity of the Poisson extension.** If `R > 0` and `u` is continuous on the circle
`sphere c R`, then `poissonExtension u c R` is continuous on the closed disc `closedBall c R`. -/
theorem continuousOn_poissonExtension {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (sphere c R)) :
    ContinuousOn (poissonExtension u c R) (closedBall c R) := by
  intro z hz
  by_cases hzlt : ‖z - c‖ < R
  · have hzball : z ∈ ball c R := mem_ball_iff_norm.2 hzlt
    have heq : poissonIntegral u c R =ᶠ[𝓝 z] poissonExtension u c R := by
      filter_upwards [isOpen_ball.mem_nhds hzball] with y hy
      exact (poissonExtension_eq_poissonIntegral_of_mem_ball hy).symm
    exact ((continuousAt_poissonIntegral (hu.circleIntegrable hR.le)
      (notMem_sphere_abs_of_mem_ball hzball)).congr heq).continuousWithinAt
  · have hzsphere : z ∈ sphere c R :=
      mem_sphere_iff_norm.2 (le_antisymm (mem_closedBall_iff_norm.1 hz) (le_of_not_gt hzlt))
    have hlim := tendsto_poissonExtension_nhdsWithin_closedBall hR hu hzsphere
    rw [ContinuousWithinAt, poissonExtension_eq_of_mem_sphere hzsphere]
    exact hlim

/-- **Radial limits of the Poisson integral.** If `R > 0`, `u` is continuous on the circle
`sphere c R` and `ζ₀` lies on it, then `poissonIntegral u c R (c + r • (ζ₀ - c))` tends to `u ζ₀` as
the real number `r` tends to `1` from below. -/
theorem tendsto_poissonIntegral_radial {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (sphere c R)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere c R) :
    Tendsto (fun r : ℝ ↦ poissonIntegral u c R (c + r • (ζ₀ - c))) (𝓝[<] 1) (𝓝 (u ζ₀)) := by
  have hζ₀n : ‖ζ₀ - c‖ = R := mem_sphere_iff_norm.1 hζ₀
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] 1, c + r • (ζ₀ - c) ∈ ball c R := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hζ₀n, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact mul_lt_of_lt_one_left hR hr.2
  have hmap : Tendsto (fun r : ℝ ↦ c + r • (ζ₀ - c)) (𝓝[<] 1) (𝓝[closedBall c R] ζ₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnear.mono fun r hr ↦ ball_subset_closedBall hr⟩
    have h : Tendsto (fun r : ℝ ↦ c + r • (ζ₀ - c)) (𝓝 1) (𝓝 (c + (1 : ℝ) • (ζ₀ - c))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 1
    rw [one_smul, add_sub_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ((tendsto_poissonExtension_nhdsWithin_closedBall hR hu hζ₀).comp hmap).congr' ?_
  filter_upwards [hnear] with r hr
  exact poissonExtension_eq_poissonIntegral_of_mem_ball hr

/-- **Dirichlet problem on a disc.** If `R > 0` and `u` is continuous on the circle `sphere c R`,
then `poissonExtension u c R` is harmonic on the open disc `ball c R` and continuous on its
closure, and equal to `u` on the circle. -/
theorem dirichletProblem_poissonExtension {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (sphere c R)) :
    InnerProductSpace.HarmonicContOnCl (poissonExtension u c R) (ball c R) ∧
      EqOn (poissonExtension u c R) u (sphere c R) :=
  ⟨.mk_ball (harmonicOnNhd_poissonExtension (hu.circleIntegrable hR.le))
      (continuousOn_poissonExtension hR hu),
    fun _ hz ↦ poissonExtension_eq_of_mem_sphere hz⟩

end Complex
