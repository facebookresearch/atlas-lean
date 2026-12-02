/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet
public import MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Continuous subharmonic functions in the plane

A continuous function `u : ℂ → ℝ` is continuous subharmonic on an open set `s`
(`Complex.IsContinuousSubharmonicOn u s`) if, on every closed disc in `s`, it lies below every
function that is harmonic on the open disc, continuous on the closed disc and at least `u` on the
boundary circle. This is the continuous case of subharmonicity, which in general only requires
upper semicontinuity. Using the solution of the Dirichlet problem on discs by the Poisson integral
(`Complex.poissonExtension`), this file develops the basic theory.

## Main definitions

* `Complex.IsContinuousSubharmonicOn u s`: continuous subharmonicity on an open set.

## Main results

* Examples and closure properties: harmonic functions and constants are continuous subharmonic
  (`InnerProductSpace.HarmonicOnNhd.isContinuousSubharmonicOn`,
  `Complex.isContinuousSubharmonicOn_const`),
  and so are maxima, restrictions to open subsets, and sums and differences with harmonic
  functions (`Complex.IsContinuousSubharmonicOn.max`, `.mono`, `.add_harmonicOnNhd`,
  `.sub_harmonicOnNhd`).
* `Complex.isContinuousSubharmonicOn_iff_le_poissonExtension`: the characterisation by the
  Poisson extension on discs, with
  `Complex.IsContinuousSubharmonicOn.le_poissonExtension_of_le_on_sphere` and the monotonicity
  of the Poisson extension
  (`Complex.poissonExtension_le_poissonExtension_of_le_on_sphere`).
* `Complex.IsContinuousSubharmonicOn.le_circleAverage`,
  `Complex.IsContinuousSubharmonicOn.le_intervalIntegral`: the sub-mean-value inequality on
  circles. `Complex.IsContinuousSubharmonicOn.upperSemicontinuous_and_le_intervalIntegral_prod`
  restates it, for continuous subharmonic functions on all of `ℂ`, in coordinates on `ℝ × ℝ`:
  upper semicontinuity together with the sub-mean-value inequality on every circle.
* Maximum principles: on discs (`Complex.IsContinuousSubharmonicOn.le_on_ball_of_le_on_sphere`),
  the local strong form (`Complex.IsContinuousSubharmonicOn.exists_ball_eq_of_isMaxOn`), on
  annuli (`Complex.IsContinuousSubharmonicOn.le_of_le_on_annulus_spheres`), and with boundary
  limits (`Complex.IsContinuousSubharmonicOn.le_zero_of_forall_nhdsWithin_sphere`).

## References

* T. Ransford, *Potential Theory in the Complex Plane*, Chapter 2 (subharmonic functions), for
  the continuous case.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Complex Metric Set Filter Topology

namespace Complex

private theorem eqOn_const_of_isMaxOn_ball {f : ℂ → ℝ} {c : ℂ} {R : ℝ} {p : ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball c R))
    (hp : p ∈ Metric.ball c R) (hmax : IsMaxOn f (Metric.ball c R) p) :
    Set.EqOn f (Function.const ℂ (f p)) (Metric.ball c R) :=
  MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple.eqOn_of_isMaxOn_complex isOpen_ball
    (convex_ball c R).isPreconnected hf hp hmax

private theorem le_zero_of_harmonicOnNhd_of_continuousOn_closedBall_of_le_zero_on_sphere
    {v : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball c R))
    (hvcont : ContinuousOn v (Metric.closedBall c R))
    (hbdy : ∀ ζ ∈ Metric.sphere c R, v ζ ≤ 0) :
    ∀ z ∈ Metric.ball c R, v z ≤ 0 := by
  obtain ⟨y, hy, hmax⟩ :=
    MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.exists_mem_frontier_isMaxOn_of_harmonicOnNhd
      isOpen_ball isBounded_ball ⟨c, mem_ball_self hR⟩ (by rwa [closure_ball c hR.ne']) hv
  rw [frontier_ball c hR.ne'] at hy
  intro z hz
  exact (hmax (subset_closure hz)).trans (hbdy y hy)

/-- A function `u : ℂ → ℝ` is *continuous subharmonic* on `s` if `s` is open, `u` is continuous on
`s`, and `u` lies below every harmonic majorant on discs: whenever `0 < R`,
`closedBall c R ⊆ s`, and `h` is harmonic on `ball c R`, continuous on `closedBall c R` and at
least `u` on `sphere c R`, then `u ≤ h` on `ball c R`.

This is the continuous version of subharmonicity; general subharmonic functions are only upper
semicontinuous. `Complex.IsContinuousSubharmonicOn.le_circleAverage` gives the sub-mean-value
inequality on circles. -/
def IsContinuousSubharmonicOn (u : ℂ → ℝ) (s : Set ℂ) : Prop :=
  IsOpen s ∧ ContinuousOn u s ∧
    ∀ (c : ℂ) (R : ℝ) (h : ℂ → ℝ), 0 < R →
      Metric.closedBall c R ⊆ s →
      InnerProductSpace.HarmonicOnNhd h (Metric.ball c R) →
      ContinuousOn h (Metric.closedBall c R) →
      (∀ ζ ∈ Metric.sphere c R, u ζ ≤ h ζ) →
      ∀ z ∈ Metric.ball c R, u z ≤ h z

/-- The domain of a continuous subharmonic function is open. -/
theorem IsContinuousSubharmonicOn.isOpen {u : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) : IsOpen s :=
  hu.1

/-- A continuous subharmonic function on `s` is continuous on `s`. -/
theorem IsContinuousSubharmonicOn.continuousOn {u : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) : ContinuousOn u s :=
  hu.2.1

/-- A function harmonic on an open set `s` is continuous subharmonic on `s`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.isContinuousSubharmonicOn {u : ℂ → ℝ} {s : Set ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u s) (hs : IsOpen s) :
    IsContinuousSubharmonicOn u s := by
  have hucont : ContinuousOn u s :=
    fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  refine ⟨hs, hucont, ?_⟩
  intro c R h hR hsub hh hhcont hbdy z hz
  have hdiff : ∀ w ∈ Metric.ball c R, (u - h) w ≤ 0 :=
    le_zero_of_harmonicOnNhd_of_continuousOn_closedBall_of_le_zero_on_sphere
      hR
      ((hu.mono (Metric.ball_subset_closedBall.trans hsub)).sub hh)
      ((hucont.mono hsub).sub hhcont)
      (fun ζ hζ => by
        simp only [Pi.sub_apply, sub_nonpos]
        exact hbdy ζ hζ)
  have hz0 := hdiff z hz
  simp only [Pi.sub_apply, sub_nonpos] at hz0
  exact hz0

/-- A constant function is continuous subharmonic on every open set. -/
theorem isContinuousSubharmonicOn_const (M : ℝ) {s : Set ℂ} (hs : IsOpen s) :
    IsContinuousSubharmonicOn (fun _ => M) s :=
  (InnerProductSpace.harmonicOnNhd_const M).isContinuousSubharmonicOn hs

/-- If `u` is continuous subharmonic on `s`, `0 < R` and `closedBall c R ⊆ s`, then `u` is at most
its Poisson extension `poissonExtension u c R` on `ball c R`. -/
theorem IsContinuousSubharmonicOn.le_poissonExtension {u : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s) :
    ∀ z ∈ Metric.ball c R, u z ≤ poissonExtension u c R z := by
  have hucont : ContinuousOn u (Metric.sphere c R) :=
    hu.2.1.mono (Metric.sphere_subset_closedBall.trans hsub)
  exact hu.2.2 c R (poissonExtension u c R) hR hsub
    (harmonicOnNhd_poissonExtension (hucont.circleIntegrable hR.le))
    (continuousOn_poissonExtension hR hucont)
    (fun ζ hζ => by
      rw [poissonExtension_eq_of_mem_sphere hζ])

/-- **Characterisation by Poisson extension.** `u` is continuous subharmonic on `s` if and only if
`s` is open, `u` is continuous on `s`, and for every closed disc `closedBall c R ⊆ s` with `0 < R`,
`u ≤ poissonExtension u c R` on `ball c R`. -/
theorem isContinuousSubharmonicOn_iff_le_poissonExtension
    {u : ℂ → ℝ} {s : Set ℂ} :
    IsContinuousSubharmonicOn u s ↔
      IsOpen s ∧ ContinuousOn u s ∧
        ∀ (c : ℂ) (R : ℝ), 0 < R → Metric.closedBall c R ⊆ s →
          ∀ z ∈ Metric.ball c R,
            u z ≤ poissonExtension u c R z := by
  constructor
  · intro hu
    exact ⟨hu.1, hu.2.1,
      fun c R hR hsub => hu.le_poissonExtension hR hsub⟩
  · intro hu
    obtain ⟨hs, hucont, hrepl⟩ := hu
    refine ⟨hs, hucont, ?_⟩
    intro c R h hR hsub hh hhcont hbdy z hz
    have husph : ContinuousOn u (Metric.sphere c R) :=
      hucont.mono (Metric.sphere_subset_closedBall.trans hsub)
    have hdiff : ∀ w ∈ Metric.ball c R,
        (poissonExtension u c R - h) w ≤ 0 :=
      le_zero_of_harmonicOnNhd_of_continuousOn_closedBall_of_le_zero_on_sphere
        hR
        ((harmonicOnNhd_poissonExtension (husph.circleIntegrable hR.le)).sub hh)
        ((continuousOn_poissonExtension hR husph).sub
          hhcont)
        (fun ζ hζ => by
          simp only [Pi.sub_apply, sub_nonpos]
          rw [poissonExtension_eq_of_mem_sphere hζ]
          exact hbdy ζ hζ)
    have hz0 := hdiff z hz
    simp only [Pi.sub_apply, sub_nonpos] at hz0
    exact le_trans (hrepl c R hR hsub z hz) hz0

/-- **Weak maximum principle on discs.** If `u` is continuous subharmonic on `s`, `0 < R`,
`closedBall c R ⊆ s` and `u ≤ M` on `sphere c R`, then `u ≤ M` on `ball c R`. -/
theorem IsContinuousSubharmonicOn.le_on_ball_of_le_on_sphere
    {u : ℂ → ℝ} {s : Set ℂ} (hu : IsContinuousSubharmonicOn u s)
    {c : ℂ} {R : ℝ} {M : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s)
    (hM : ∀ ζ ∈ Metric.sphere c R, u ζ ≤ M) :
    ∀ z ∈ Metric.ball c R, u z ≤ M :=
  hu.2.2 c R (fun _ => M) hR hsub
    (InnerProductSpace.harmonicOnNhd_const M) continuousOn_const hM

/-- If `u` is continuous subharmonic on `s`, `0 < R` and `closedBall c R ⊆ s`, then some point `q`
of `sphere c R` satisfies `u z ≤ u q` for all `z ∈ ball c R`. -/
theorem IsContinuousSubharmonicOn.exists_mem_sphere_le
    {u : ℂ → ℝ} {s : Set ℂ} (hu : IsContinuousSubharmonicOn u s)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s) :
    ∃ q ∈ Metric.sphere c R,
      ∀ z ∈ Metric.ball c R, u z ≤ u q := by
  have husph : ContinuousOn u (Metric.sphere c R) :=
    hu.2.1.mono (Metric.sphere_subset_closedBall.trans hsub)
  have hne : (Metric.sphere c R).Nonempty :=
    ⟨c + (R : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
      simp [Complex.norm_real, abs_of_pos hR]⟩
  obtain ⟨q, hq, hqmax⟩ :=
    (isCompact_sphere c R).exists_isMaxOn hne husph
  exact ⟨q, hq, fun z hz =>
    hu.le_on_ball_of_le_on_sphere hR hsub
      (fun ζ hζ => hqmax hζ) z hz⟩

/-- The pointwise maximum of two continuous subharmonic functions on `s` is continuous subharmonic
on `s`. -/
theorem IsContinuousSubharmonicOn.max {u v : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) (hv : IsContinuousSubharmonicOn v s) :
    IsContinuousSubharmonicOn (fun z => max (u z) (v z)) s := by
  refine ⟨hu.1, fun x hx => (hu.2.1 x hx).max (hv.2.1 x hx), ?_⟩
  intro c R h hR hsub hh hhcont hbdy z hz
  have hu_le : u z ≤ h z :=
    hu.2.2 c R h hR hsub hh hhcont
      (fun ζ hζ => le_trans (le_max_left _ _) (hbdy ζ hζ)) z hz
  have hv_le : v z ≤ h z :=
    hv.2.2 c R h hR hsub hh hhcont
      (fun ζ hζ => le_trans (le_max_right _ _) (hbdy ζ hζ)) z hz
  exact max_le hu_le hv_le

/-- **Sub-mean-value inequality.** If `u` is continuous subharmonic on `s`, `0 < R` and
`closedBall c R ⊆ s`, then `u c` is at most the average of `u` over `sphere c R`. -/
theorem IsContinuousSubharmonicOn.le_circleAverage {u : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s) :
    u c ≤ Real.circleAverage u c R := by
  have hle := hu.le_poissonExtension hR hsub c
    (Metric.mem_ball_self hR)
  have hrepl : poissonExtension u c R c =
      Real.circleAverage u c R := by
    have husph : ContinuousOn u (Metric.sphere c R) :=
      hu.2.1.mono (Metric.sphere_subset_closedBall.trans hsub)
    rw [poissonExtension_eq_poissonIntegral_of_mem_ball (Metric.mem_ball_self hR)]
    set A : ℝ := Real.circleAverage u c R with hA
    have hsub_eq := poissonIntegral_sub_const husph (Metric.mem_ball_self hR) A
    have hkernel : Set.EqOn
        (fun ζ => poissonKernel c c ζ * (u ζ - A))
        (fun ζ => u ζ - A)
        (Metric.sphere c |R|) := by
      intro ζ hζ
      rw [abs_of_pos hR] at hζ
      have hR2 : R ^ 2 ≠ 0 := by positivity
      simp only
      rw [poissonKernel_eq_of_mem_sphere hζ, sub_self, norm_zero, mem_sphere_iff_norm.1 hζ,
        zero_pow two_ne_zero, sub_zero, div_self hR2, one_mul]
    have havg0 : Real.circleAverage
        (fun ζ => poissonKernel c c ζ * (u ζ - A)) c R = 0 := by
      rw [Real.circleAverage_congr_sphere hkernel]
      have hint1 : CircleIntegrable u c R :=
        husph.circleIntegrable hR.le
      have hint2 : CircleIntegrable (fun _ : ℂ => A) c R :=
        circleIntegrable_const A c R
      have hfun : (fun ζ => u ζ - A) = (u - fun _ => A) := by
        funext ζ
        simp [Pi.sub_apply]
      rw [hfun, Real.circleAverage_sub hint1 hint2,
        Real.circleAverage_const, ← hA, sub_self]
    rw [havg0] at hsub_eq
    exact sub_eq_zero.mp hsub_eq
  rw [hrepl] at hle
  exact hle

/-- **Monotonicity of the Poisson extension.** If `0 < R`, `u` and `v` are continuous on
`sphere c R` and `u ≤ v` there, then `poissonExtension u c R ≤ poissonExtension v c R`
on `ball c R`. -/
theorem poissonExtension_le_poissonExtension_of_le_on_sphere
    {u v : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (husph : ContinuousOn u (Metric.sphere c R))
    (hvsph : ContinuousOn v (Metric.sphere c R))
    (huv : ∀ ζ ∈ Metric.sphere c R, u ζ ≤ v ζ) :
    ∀ z ∈ Metric.ball c R,
      poissonExtension u c R z ≤ poissonExtension v c R z := by
  have hdiff : ∀ w ∈ Metric.ball c R,
      (poissonExtension u c R - poissonExtension v c R) w
        ≤ 0 :=
    le_zero_of_harmonicOnNhd_of_continuousOn_closedBall_of_le_zero_on_sphere
      hR
      ((harmonicOnNhd_poissonExtension (husph.circleIntegrable hR.le)).sub
        (harmonicOnNhd_poissonExtension (hvsph.circleIntegrable hR.le)))
      ((continuousOn_poissonExtension hR husph).sub
        (continuousOn_poissonExtension hR hvsph))
      (fun ζ hζ => by
        have huζ : poissonExtension u c R ζ = u ζ :=
          poissonExtension_eq_of_mem_sphere hζ
        have hvζ : poissonExtension v c R ζ = v ζ :=
          poissonExtension_eq_of_mem_sphere hζ
        simp only [Pi.sub_apply, sub_nonpos]
        rw [huζ, hvζ]
        exact huv ζ hζ)
  intro z hz
  have hz0 := hdiff z hz
  simp only [Pi.sub_apply, sub_nonpos] at hz0
  exact hz0

/-- If `u` is continuous subharmonic on `s`, `0 < R`, `closedBall c R ⊆ s`, `v` is continuous on
`sphere c R` and `u ≤ v` there, then `u ≤ poissonExtension v c R` on `ball c R`. -/
theorem IsContinuousSubharmonicOn.le_poissonExtension_of_le_on_sphere
    {u v : ℂ → ℝ} {s : Set ℂ} (hu : IsContinuousSubharmonicOn u s)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hsub : Metric.closedBall c R ⊆ s)
    (hvsph : ContinuousOn v (Metric.sphere c R)) (huv : ∀ ζ ∈ Metric.sphere c R, u ζ ≤ v ζ) :
    ∀ z ∈ Metric.ball c R, u z ≤ poissonExtension v c R z :=
  hu.2.2 c R (poissonExtension v c R) hR hsub
    (harmonicOnNhd_poissonExtension (hvsph.circleIntegrable hR.le))
    (continuousOn_poissonExtension hR hvsph)
    (fun ζ hζ ↦ by rw [poissonExtension_eq_of_mem_sphere hζ]; exact huv ζ hζ)

/-- If `u` is continuous subharmonic on `s`, `0 < R` and `closedBall c R ⊆ s`, then
`poissonExtension u c R` is at least `u` on `ball c R`, harmonic on `ball c R`, continuous on
`closedBall c R`, and equal to `u` on `sphere c R`. -/
theorem IsContinuousSubharmonicOn.poissonExtension_specification
    {u : ℂ → ℝ} {s : Set ℂ} (hu : IsContinuousSubharmonicOn u s)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s) :
    (∀ z ∈ Metric.ball c R, u z ≤ poissonExtension u c R z) ∧
      InnerProductSpace.HarmonicOnNhd (poissonExtension u c R)
        (Metric.ball c R) ∧
      ContinuousOn (poissonExtension u c R)
        (Metric.closedBall c R) ∧
      ∀ ζ ∈ Metric.sphere c R, poissonExtension u c R ζ = u ζ := by
  have husph : ContinuousOn u (Metric.sphere c R) :=
    hu.2.1.mono (Metric.sphere_subset_closedBall.trans hsub)
  exact ⟨hu.le_poissonExtension hR hsub,
    harmonicOnNhd_poissonExtension (husph.circleIntegrable hR.le),
    continuousOn_poissonExtension hR husph,
    fun ζ hζ => poissonExtension_eq_of_mem_sphere hζ⟩

/-- A continuous subharmonic function on `s` is continuous subharmonic on every open subset of
`s`. -/
theorem IsContinuousSubharmonicOn.mono {v : ℂ → ℝ} {s t : Set ℂ}
    (hv : IsContinuousSubharmonicOn v s) (ht : IsOpen t) (hts : t ⊆ s) :
    IsContinuousSubharmonicOn v t := by
  refine ⟨ht, hv.2.1.mono hts, fun a r h hR hsub hh hhcont hbdy z hz =>
    hv.2.2 a r h hR (hsub.trans hts) hh hhcont hbdy z hz⟩

/-- Adding a function harmonic on `s` to a continuous subharmonic function on `s` gives a continuous
subharmonic function on `s`. -/
theorem IsContinuousSubharmonicOn.add_harmonicOnNhd {v h : ℂ → ℝ} {s : Set ℂ}
    (hv : IsContinuousSubharmonicOn v s)
    (hh : InnerProductSpace.HarmonicOnNhd h s) :
    IsContinuousSubharmonicOn (v + h) s := by
  refine ⟨hv.1, hv.2.1.add hh.continuousOn, ?_⟩
  intro a r k hR hsub kk kkcont hbdy z hz
  have hbdy' : ∀ ζ ∈ Metric.sphere a r, v ζ ≤ (k - h) ζ := by
    intro ζ hζ
    have hb := hbdy ζ hζ
    simp only [Pi.add_apply, Pi.sub_apply] at hb ⊢
    linarith
  have hle := hv.2.2 a r (k - h) hR hsub
    (kk.sub (hh.mono (Metric.ball_subset_closedBall.trans hsub)))
    (kkcont.sub (hh.continuousOn.mono hsub)) hbdy' z hz
  simp only [Pi.add_apply, Pi.sub_apply] at hle ⊢
  linarith

/-- Subtracting a function harmonic on `s` from a continuous subharmonic function on `s` gives a
continuous subharmonic function on `s`. -/
theorem IsContinuousSubharmonicOn.sub_harmonicOnNhd {v h : ℂ → ℝ} {s : Set ℂ}
    (hv : IsContinuousSubharmonicOn v s)
    (hh : InnerProductSpace.HarmonicOnNhd h s) :
    IsContinuousSubharmonicOn (v - h) s := by
  have hsum := IsContinuousSubharmonicOn.add_harmonicOnNhd hv hh.neg
  have hfun : (v + -h) = (v - h) := by
    funext z
    change v z + -(h z) = v z - h z
    ring
  rwa [hfun] at hsum

/-- **Strong maximum principle, local form.** If `v` is continuous subharmonic on `s` and attains
its maximum over `s` at `p ∈ s`, then `v` is constant, equal to `v p`, on some ball around `p`
contained in `s`. -/
theorem IsContinuousSubharmonicOn.exists_ball_eq_of_isMaxOn
    {v : ℂ → ℝ} {s : Set ℂ} (hv : IsContinuousSubharmonicOn v s) {p : ℂ}
    (hp : p ∈ s) (hmax : IsMaxOn v s p) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball p ρ ⊆ s ∧
      ∀ z ∈ Metric.ball p ρ, v z = v p := by
  obtain ⟨R₀, hR₀, hball₀⟩ := Metric.isOpen_iff.mp hv.1 p hp
  refine ⟨R₀, hR₀, hball₀, fun z hz => ?_⟩
  by_cases hz0 : z = p
  · rw [hz0]
  · set r : ℝ := dist z p with hrdef
    have hrpos : 0 < r := dist_pos.mpr hz0
    have hrlt : r < R₀ := Metric.mem_ball.mp hz
    have hclosed : Metric.closedBall p r ⊆ s :=
      fun w hw => hball₀ (Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hrlt))
    have hvSph : ContinuousOn v (Metric.sphere p r) :=
      hv.2.1.mono (Metric.sphere_subset_closedBall.trans hclosed)
    set h : ℂ → ℝ := poissonExtension v p r with hhdef
    have hharm : InnerProductSpace.HarmonicOnNhd h (Metric.ball p r) :=
      harmonicOnNhd_poissonExtension (hvSph.circleIntegrable hrpos.le)
    have hhcont : ContinuousOn h (Metric.closedBall p r) :=
      continuousOn_poissonExtension hrpos hvSph
    have hbdyEq : ∀ ζ ∈ Metric.sphere p r, h ζ = v ζ :=
      fun ζ hζ => poissonExtension_eq_of_mem_sphere hζ
    have hcentre_le : v p ≤ h p :=
      hv.le_poissonExtension hrpos hclosed p
        (Metric.mem_ball_self hrpos)
    have hh_le : ∀ w ∈ Metric.ball p r, h w ≤ v p := by
      have hdiff : ∀ w ∈ Metric.ball p r, (h - fun _ : ℂ => v p) w ≤ 0 :=
        le_zero_of_harmonicOnNhd_of_continuousOn_closedBall_of_le_zero_on_sphere
          hrpos (hharm.sub (InnerProductSpace.harmonicOnNhd_const (v p)))
          (hhcont.sub continuousOn_const)
          (fun ζ hζ => by
            simp only [Pi.sub_apply, sub_nonpos]
            rw [hbdyEq ζ hζ]
            exact hmax (hclosed (Metric.sphere_subset_closedBall hζ)))
      intro w hw
      have hw0 := hdiff w hw
      simp only [Pi.sub_apply, sub_nonpos] at hw0
      exact hw0
    have hhcentre : h p = v p :=
      le_antisymm (hh_le p (Metric.mem_ball_self hrpos)) hcentre_le
    have hconst : Set.EqOn h (Function.const ℂ (v p)) (Metric.ball p r) := by
      have hc := eqOn_const_of_isMaxOn_ball hharm
        (Metric.mem_ball_self hrpos) (p := p) (by
          intro w hw
          change h w ≤ h p
          rw [hhcentre]
          exact hh_le w hw)
      intro w hw
      have hw1 := hc hw
      rw [Function.const_apply, hhcentre] at hw1
      exact hw1
    have hzSph : z ∈ Metric.sphere p r := Metric.mem_sphere.mpr rfl
    have hh_z : h z = v p := by
      have hzcl : z ∈ Metric.closedBall p r :=
        Metric.sphere_subset_closedBall hzSph
      have hzclosure : z ∈ closure (Metric.ball p r) := by
        rw [closure_ball p hrpos.ne']
        exact hzcl
      have hne : (𝓝[Metric.ball p r] z).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hzclosure
      have htend_vp : Filter.Tendsto h (𝓝[Metric.ball p r] z)
          (𝓝 (v p)) := by
        apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hconst hw).symm
      have htend_h : Filter.Tendsto h (𝓝[Metric.ball p r] z)
          (𝓝 (h z)) :=
        (hhcont z hzcl).mono_left
          (nhdsWithin_mono z Metric.ball_subset_closedBall)
      exact tendsto_nhds_unique htend_h htend_vp
    rw [← hbdyEq z hzSph]
    exact hh_z

/-- For `0 < δ < r`, the closed annulus `{z | δ ≤ ‖z - c‖ ≤ r}` is path-connected. -/
theorem isPathConnected_closedAnnulus {c : ℂ} {δ r : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) :
    IsPathConnected {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    simp
  have hsphere : IsPathConnected (Metric.sphere c δ) :=
    isPathConnected_sphere hrank c hδ.le
  have key : ∀ x ∈ {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r},
      JoinedIn {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} x
        (c + (δ / ‖x - c‖) • (x - c)) := by
    intro x hx
    have hnorm_pos : 0 < ‖x - c‖ := lt_of_lt_of_le hδ hx.1
    have hnorm_le : ‖x - c‖ ≤ r := hx.2
    set k : ℝ := δ / ‖x - c‖ with hk
    have hkpos : 0 < k := by positivity
    have hkle : k ≤ 1 := by
      rw [hk, div_le_one hnorm_pos]
      exact hx.1
    set x' : ℂ := c + k • (x - c) with hx'
    have hx'ann : x' ∈ {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
      have h1 : x' - c = k • (x - c) := by
        rw [hx']; abel
      refine ⟨?_, ?_⟩
      · rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hkpos, hk]
        rw [div_mul_cancel₀ δ hnorm_pos.ne']
      · rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hkpos]
        calc k * ‖x - c‖ ≤ 1 * ‖x - c‖ :=
              mul_le_mul_of_nonneg_right hkle (norm_nonneg _)
          _ = ‖x - c‖ := one_mul _
          _ ≤ r := hnorm_le
    apply JoinedIn.of_segment_subset
    intro z hz
    obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hz
    have hdecomp : z - c = (a + b * k) • (x - c) := by
      have e1 : a • x = a • c + a • (x - c) := by
        rw [← smul_add]
        congr 1
        abel
      have e2 : b • x' = b • c + (b * k) • (x - c) := by
        rw [hx', smul_add, smul_smul]
      have hc : a • c + b • c = c := by
        rw [← add_smul, hab, one_smul]
      calc z - c = a • x + b • x' - c := by rw [hz_eq]
        _ = (a • c + b • c) + (a • (x - c) + (b * k) • (x - c)) - c := by
            rw [e1, e2]; abel
        _ = c + (a + b * k) • (x - c) - c := by
            rw [hc, ← add_smul]
        _ = (a + b * k) • (x - c) := by abel
    have hcoeff_nonneg : 0 ≤ a + b * k :=
      add_nonneg ha (mul_nonneg hb hkpos.le)
    have hcoeff_le : a + b * k ≤ 1 := by
      have hbk : b * k ≤ b * 1 := mul_le_mul_of_nonneg_left hkle hb
      rw [mul_one] at hbk
      linarith
    have hcoeff_ge : k ≤ a + b * k := by
      calc k = k * (a + b) := by rw [hab, mul_one]
        _ ≤ a + b * k := by
            have h1 : k * a ≤ a := by
              calc k * a ≤ 1 * a :=
                    mul_le_mul_of_nonneg_right hkle ha
                _ = a := one_mul _
            have h2 : k * b ≤ b * k := by rw [mul_comm]
            calc k * (a + b) = k * a + k * b := by ring
              _ ≤ a + b * k := add_le_add h1 h2
    have hznorm : ‖z - c‖ = (a + b * k) * ‖x - c‖ := by
      rw [hdecomp, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hcoeff_nonneg]
    refine ⟨?_, ?_⟩
    · rw [hznorm]
      calc δ = k * ‖x - c‖ := by
            rw [hk, div_mul_cancel₀ δ hnorm_pos.ne']
        _ ≤ (a + b * k) * ‖x - c‖ :=
            mul_le_mul_of_nonneg_right hcoeff_ge (norm_nonneg _)
    · rw [hznorm]
      calc (a + b * k) * ‖x - c‖ ≤ 1 * ‖x - c‖ :=
            mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
        _ = ‖x - c‖ := one_mul _
        _ ≤ r := hnorm_le
  set x₀ : ℂ := c + ((δ : ℝ) : ℂ) with hx₀def
  have hx₀norm : ‖x₀ - c‖ = δ := by
    rw [hx₀def]
    have h1 : (c + ((δ : ℝ) : ℂ)) - c = ((δ : ℝ) : ℂ) := by abel
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hx₀mem : x₀ ∈ {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} :=
    ⟨hx₀norm.ge, by rw [hx₀norm]; exact hδr.le⟩
  have hx₀sphere : x₀ ∈ Metric.sphere c δ := by
    rw [Metric.mem_sphere, dist_eq_norm]
    exact hx₀norm
  refine ⟨x₀, hx₀mem, fun y hy => ?_⟩
  have hy' := key y hy
  have hsub : Metric.sphere c δ ⊆
      {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
    intro z hz
    have hzn : ‖z - c‖ = δ := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hz
    exact ⟨hzn.ge, by rw [hzn]; exact hδr.le⟩
  have hmemy : (c + (δ / ‖y - c‖) • (y - c)) ∈ Metric.sphere c δ := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hnorm_pos : 0 < ‖y - c‖ := lt_of_lt_of_le hδ hy.1
    have h1 : (c + (δ / ‖y - c‖) • (y - c)) - c =
        (δ / ‖y - c‖) • (y - c) := by abel
    rw [h1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < δ / ‖y - c‖)]
    field_simp
  have hxy_sphere : JoinedIn {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} x₀
      (c + (δ / ‖y - c‖) • (y - c)) :=
    (hsphere.joinedIn _ hx₀sphere _ hmemy).mono hsub
  exact hxy_sphere.trans hy'.symm

/-- **Maximum principle on annuli.** Let `0 < δ < r` and let `v` be continuous subharmonic on an
open set `s` containing the closed annulus `{z | δ ≤ ‖z - c‖ ≤ r}`. If `v ≤ M` on the circles
`sphere c δ` and `sphere c r`, then `v ≤ M` on that closed annulus. -/
theorem IsContinuousSubharmonicOn.le_of_le_on_annulus_spheres {v : ℂ → ℝ} {s : Set ℂ} {c : ℂ}
    {δ r M : ℝ} (hv : IsContinuousSubharmonicOn v s) (hδ : 0 < δ) (hδr : δ < r)
    (hA : ∀ z : ℂ, δ ≤ ‖z - c‖ → ‖z - c‖ ≤ r → z ∈ s)
    (hinner : ∀ ζ ∈ Metric.sphere c δ, v ζ ≤ M)
    (houter : ∀ ζ ∈ Metric.sphere c r, v ζ ≤ M) :
    ∀ z : ℂ, δ ≤ ‖z - c‖ → ‖z - c‖ ≤ r → v z ≤ M := by
  set A : Set ℂ := {z : ℂ | δ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} with hAdef
  have hAclosed : IsClosed A := by
    have heq : A = (fun z : ℂ => ‖z - c‖) ⁻¹' Set.Icc δ r := by
      ext z
      simp [hAdef, Set.mem_Icc]
    rw [heq]
    exact isClosed_Icc.preimage
      ((continuous_id.sub continuous_const).norm)
  have hAcompact : IsCompact A :=
    (isCompact_closedBall c r).of_isClosed_subset hAclosed
      (fun z hz => Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]
        exact hz.2))
  have hAne : A.Nonempty :=
    ⟨c + ((δ : ℝ) : ℂ), by
      have h1 : ‖(c + ((δ : ℝ) : ℂ)) - c‖ = δ := by
        have he : (c + ((δ : ℝ) : ℂ)) - c = ((δ : ℝ) : ℂ) := by abel
        rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact ⟨h1.ge, by rw [h1]; exact hδr.le⟩⟩
  have hAsub : A ⊆ s := fun z hz ↦ hA z hz.1 hz.2
  have hAcont : ContinuousOn v A := hv.2.1.mono hAsub
  obtain ⟨p, hpA, hpmax⟩ := hAcompact.exists_isMaxOn hAne hAcont
  have hvple : v p ≤ M := by
    by_contra hnot
    have hnot : M < v p := not_le.mp hnot
    have hp_ne_δ : ‖p - c‖ ≠ δ := by
      intro heq
      have hsph : p ∈ Metric.sphere c δ := by
        rw [Metric.mem_sphere, dist_eq_norm]
        exact heq
      have hb := hinner p hsph
      linarith
    have hp_ne_r : ‖p - c‖ ≠ r := by
      intro heq
      have hsph : p ∈ Metric.sphere c r := by
        rw [Metric.mem_sphere, dist_eq_norm]
        exact heq
      have hb := houter p hsph
      linarith
    set s' : Set ℂ := {z : ℂ | δ < ‖z - c‖ ∧ ‖z - c‖ < r} with hs'def
    have hs'open : IsOpen s' := by
      have h1 : IsOpen {z : ℂ | δ < ‖z - c‖} :=
        isOpen_lt continuous_const
          ((continuous_id.sub continuous_const).norm)
      have h2 : IsOpen {z : ℂ | ‖z - c‖ < r} := by
        have heq2 : {z : ℂ | ‖z - c‖ < r} = Metric.ball c r := by
          ext z
          simp [Metric.mem_ball, dist_eq_norm]
        rw [heq2]
        exact Metric.isOpen_ball
      exact h1.inter h2
    have hs'sub : s' ⊆ s := fun z hz ↦ hA z hz.1.le hz.2.le
    have hv' : IsContinuousSubharmonicOn v s' :=
      IsContinuousSubharmonicOn.mono hv hs'open hs'sub
    have hlevel_ball : ∀ x : ℂ, x ∈ A → v x = v p →
        ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ s' ∧
          ∀ z ∈ Metric.ball x ρ, v z = v p := by
      intro x hxA hxEq
      have hx_ne_δ : ‖x - c‖ ≠ δ := by
        intro heq
        have hsph : x ∈ Metric.sphere c δ := by
          rw [Metric.mem_sphere, dist_eq_norm]
          exact heq
        have hb := hinner x hsph
        rw [hxEq] at hb
        linarith
      have hx_ne_r : ‖x - c‖ ≠ r := by
        intro heq
        have hsph : x ∈ Metric.sphere c r := by
          rw [Metric.mem_sphere, dist_eq_norm]
          exact heq
        have hb := houter x hsph
        rw [hxEq] at hb
        linarith
      have hx' : x ∈ s' :=
        ⟨lt_of_le_of_ne hxA.1 (Ne.symm hx_ne_δ),
          lt_of_le_of_ne hxA.2 hx_ne_r⟩
      have hmaxx : IsMaxOn v s' x := by
        intro y hy
        change v y ≤ v x
        rw [hxEq]
        exact hpmax ⟨hy.1.le, hy.2.le⟩
      obtain ⟨ρ, hρ, hρball, hρeq⟩ :=
        IsContinuousSubharmonicOn.exists_ball_eq_of_isMaxOn hv' hx' hmaxx
      exact ⟨ρ, hρ, hρball, fun z hz => by
        have hz1 := hρeq z hz
        rw [hxEq] at hz1
        exact hz1⟩
    have hAconn : IsConnected A :=
      (isPathConnected_closedAnnulus hδ hδr).isConnected
    have : ConnectedSpace A := isConnected_iff_connectedSpace.mp hAconn
    set U : Set A := {x : A | v (x : ℂ) = v p} with hUdef
    have hcont_subtype : Continuous (fun x : A => v (x : ℂ)) :=
      continuousOn_iff_continuous_domRestrict.mp hAcont
    have hUclosed : IsClosed U :=
      isClosed_singleton.preimage hcont_subtype
    have hUopen : IsOpen U := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      have hxEq : v (x : ℂ) = v p := hx
      obtain ⟨ρ, hρ, hρball, hρeq⟩ := hlevel_ball (x : ℂ) x.2 hxEq
      refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℂ) ρ, ?_, ?_, ?_⟩
      · intro y hy
        have hyball : (y : ℂ) ∈ Metric.ball (x : ℂ) ρ := hy
        have hvy : v (y : ℂ) = v p := hρeq (y : ℂ) hyball
        exact hvy
      · exact continuous_subtype_val.isOpen_preimage
          (Metric.ball (x : ℂ) ρ) Metric.isOpen_ball
      · exact Metric.mem_ball_self hρ
    have hUne : U.Nonempty := ⟨⟨p, hpA⟩, rfl⟩
    have hUclopen : IsClopen U := ⟨hUclosed, hUopen⟩
    have hUuniv : U = Set.univ := hUclopen.eq_univ hUne
    set q : ℂ := c + ((r : ℝ) : ℂ) with hqdef
    have hqnorm : ‖q - c‖ = r := by
      rw [hqdef]
      have he : (c + ((r : ℝ) : ℂ)) - c = ((r : ℝ) : ℂ) := by abel
      rw [he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_trans hδ hδr)]
    have hqA : q ∈ A := ⟨by rw [hqnorm]; exact hδr.le, hqnorm.le⟩
    have hqU : (⟨q, hqA⟩ : A) ∈ U := by
      rw [hUuniv]
      exact Set.mem_univ _
    have hqEq : v q = v p := hqU
    have hqsph : q ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      exact hqnorm
    have hbq := houter q hqsph
    linarith
  intro z hzδ hzr
  exact le_trans (hpmax ⟨hzδ, hzr⟩) hvple

private theorem exists_forall_lt_of_forall_nhdsWithin_sphere {W : ℂ → ℝ}
    {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : ∀ ζ ∈ Metric.sphere a ρ, ∀ η : ℝ, 0 < η →
      ∀ᶠ z in nhdsWithin ζ (Metric.ball a ρ), W z < η)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball a ρ,
      Metric.infDist z (Metric.sphere a ρ) < δ → W z < η := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ z : ℂ, z ∈ Metric.ball a ρ ∧
      Metric.infDist z (Metric.sphere a ρ) < 1 / (n + 1 : ℝ) ∧
        η ≤ W z := by
    intro n
    have hδ : (0:ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨z, hzball, hzδ, hzW⟩ := hcon _ hδ
    exact ⟨z, hzball, by exact_mod_cast hzδ, hzW⟩
  choose z hzball hzδ hzW using hseq
  obtain ⟨ζ, hζclosed, φ, hφmono, hφtend⟩ :=
    (isCompact_closedBall a ρ).tendsto_subseq
      (fun n => Metric.ball_subset_closedBall (hzball n))
  have hdist0 : Filter.Tendsto
      (fun n => Metric.infDist (z (φ n)) (Metric.sphere a ρ))
      Filter.atTop (nhds 0) := by
    have hlim1 : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (n + 1 : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    apply squeeze_zero (fun n => Metric.infDist_nonneg) _ hlim1
    intro n
    have h1 := hzδ (φ n)
    have h2 : (1:ℝ) / (φ n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < n + 1)
      have hle : n ≤ φ n := hφmono.id_le n
      have hcast : (n:ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
        exact_mod_cast (by omega : n + 1 ≤ φ n + 1)
      exact hcast
    exact le_trans h1.le h2
  have hζdist : Metric.infDist ζ (Metric.sphere a ρ) = 0 :=
    tendsto_nhds_unique
      ((Metric.continuous_infDist_pt (Metric.sphere a ρ)).continuousAt.tendsto.comp
        hφtend) hdist0
  have hζsph : ζ ∈ Metric.sphere a ρ := by
    have hne : (Metric.sphere a ρ).Nonempty :=
      ⟨a + (ρ : ℂ), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
        simp [Complex.norm_real, abs_of_pos hρ]⟩
    have hζcl : ζ ∈ closure (Metric.sphere a ρ) := by
      rw [Metric.mem_closure_iff_infDist_zero hne]
      exact hζdist
    rwa [Metric.isClosed_sphere.closure_eq] at hζcl
  have htendWithin : Filter.Tendsto (fun n => z (φ n)) Filter.atTop
      (nhdsWithin ζ (Metric.ball a ρ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hφtend, Filter.Eventually.of_forall (fun n => hzball (φ n))⟩
  have hev : ∀ᶠ n in Filter.atTop, W (z (φ n)) < η :=
    htendWithin.eventually (hlim ζ hζsph η hη)
  obtain ⟨n, hnlt, hnge⟩ :=
    (hev.and (Filter.Eventually.of_forall (fun n => hzW (φ n)))).exists
  linarith

/-- **Maximum principle with boundary limits.** Let `W` be continuous subharmonic on `ball a ρ`.
If, at every point `ζ` of `sphere a ρ` and for every `η > 0`, eventually `W z < η` as `z` tends to
`ζ` within `ball a ρ`, then `W ≤ 0` on `ball a ρ`. -/
theorem IsContinuousSubharmonicOn.le_zero_of_forall_nhdsWithin_sphere
    {W : ℂ → ℝ} {a : ℂ} {ρ : ℝ} (hsub : IsContinuousSubharmonicOn W (Metric.ball a ρ))
    (hlim : ∀ ζ ∈ Metric.sphere a ρ, ∀ η : ℝ, 0 < η →
      ∀ᶠ z in nhdsWithin ζ (Metric.ball a ρ), W z < η) :
    ∀ z ∈ Metric.ball a ρ, W z ≤ 0 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · intro z hz
    exact absurd (dist_nonneg.trans_lt (Metric.mem_ball.1 hz)) (not_lt.2 hρ)
  have key : ∀ η : ℝ, 0 < η → ∀ z ∈ Metric.ball a ρ, W z < η := by
    intro η hη z hz
    obtain ⟨δ, hδpos, hδ⟩ :=
      exists_forall_lt_of_forall_nhdsWithin_sphere hρ hlim hη
    have hzda : dist z a < ρ := Metric.mem_ball.mp hz
    have hmaxlt : Max.max (dist z a) (ρ - δ) < ρ := by
      rcases le_total (dist z a) (ρ - δ) with hle | hle
      · rw [max_eq_right hle]
        linarith
      · rw [max_eq_left hle]
        exact hzda
    obtain ⟨R, hRmax, hRlt⟩ := exists_between hmaxlt
    have hRgt : dist z a < R := lt_of_le_of_lt (le_max_left _ _) hRmax
    have hRδ : ρ - δ < R := lt_of_le_of_lt (le_max_right _ _) hRmax
    have hRpos : 0 < R := lt_of_le_of_lt dist_nonneg hRgt
    have hsphne : (Metric.sphere a R).Nonempty :=
      ⟨a + (R : ℂ), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
        simp [Complex.norm_real, abs_of_pos hRpos]⟩
    have hcontsph : ContinuousOn W (Metric.sphere a R) :=
      hsub.2.1.mono (fun w hw =>
        Metric.mem_ball.mpr (by
          have h := Metric.mem_sphere.mp hw
          rw [h]
          exact hRlt))
    obtain ⟨q, hq, hqmax⟩ :=
      (isCompact_sphere a R).exists_isMaxOn hsphne hcontsph
    have hqball : q ∈ Metric.ball a ρ :=
      Metric.mem_ball.mpr (by
        have h := Metric.mem_sphere.mp hq
        rw [h]
        exact hRlt)
    have hqη : W q < η := by
      apply hδ q hqball
      have hp : a + (ρ / R) • (q - a) ∈ Metric.sphere a ρ := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hρ.le hRpos.le)]
        have hqdist : ‖q - a‖ = R := by
          have h := Metric.mem_sphere.mp hq
          rw [dist_eq_norm] at h
          exact h
        rw [hqdist, div_mul_cancel₀ _ hRpos.ne']
      have hle : Metric.infDist q (Metric.sphere a ρ) ≤
          dist q (a + (ρ / R) • (q - a)) :=
        Metric.infDist_le_dist_of_mem hp
      apply lt_of_le_of_lt hle
      have hqdist : dist q a = R := Metric.mem_sphere.mp hq
      have hqp : dist q (a + (ρ / R) • (q - a)) = ρ - R := by
        rw [dist_eq_norm]
        have hvec : q - (a + (ρ / R) • (q - a)) =
            (1 - ρ / R) • (q - a) := by
          rw [sub_smul, one_smul]
          abel
        rw [hvec, norm_smul, Real.norm_eq_abs]
        have hqnorm : ‖q - a‖ = R := by
          rw [← dist_eq_norm]
          exact hqdist
        rw [hqnorm]
        have hsign : (1:ℝ) - ρ / R ≤ 0 := by
          have hdiv : (1:ℝ) ≤ ρ / R := by
            rw [le_div_iff₀ hRpos]
            have h : (1:ℝ) * R ≤ ρ := by linarith [hRlt]
            linarith
          linarith
        rw [abs_of_nonpos hsign]
        field_simp
        ring
      rw [hqp]
      linarith
    have hzR : z ∈ Metric.ball a R := Metric.mem_ball.mpr hRgt
    have hclosed : Metric.closedBall a R ⊆ Metric.ball a ρ :=
      fun w hw => Metric.mem_ball.mpr (by
        have h := Metric.mem_closedBall.mp hw
        linarith [hRlt])
    have hle := hsub.le_on_ball_of_le_on_sphere hRpos hclosed
      (fun ζ hζ => hqmax hζ) z hzR
    linarith
  intro z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := key ε hε z hz
  linarith

/-- **Sub-mean-value inequality, integral form.** If `u` is continuous subharmonic on `s`, `0 < R`
and `closedBall c R ⊆ s`, then `u c ≤ (2π)⁻¹ ∫₀^{2π} u (c + R e^{iθ}) dθ`. -/
theorem IsContinuousSubharmonicOn.le_intervalIntegral {u : ℂ → ℝ} {s : Set ℂ}
    (hu : IsContinuousSubharmonicOn u s) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c R ⊆ s) :
    u c ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (c + R * Complex.exp (θ * I)) := by
  have h := hu.le_circleAverage hR hsub
  rw [Real.circleAverage_def, smul_eq_mul] at h
  rw [one_div]
  exact h

/-- **Continuous subharmonic functions on the plane are subharmonic in the coordinate sense.** If
`u` is continuous subharmonic on all of `ℂ`, then `φ (x, y) = u (x + y i)` is upper semicontinuous
and, for every point `p` of `ℝ × ℝ` and every `r > 0`,
`φ p ≤ (2π)⁻¹ ∫₀^{2π} φ (p.1 + r cos θ, p.2 + r sin θ) dθ`. -/
theorem IsContinuousSubharmonicOn.upperSemicontinuous_and_le_intervalIntegral_prod {u : ℂ → ℝ}
    (hu : IsContinuousSubharmonicOn u Set.univ) :
    UpperSemicontinuous (fun p : ℝ × ℝ ↦ u ⟨p.1, p.2⟩) ∧ ∀ (p : ℝ × ℝ) (r : ℝ), 0 < r →
      u ⟨p.1, p.2⟩ ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ⟨p.1 + r * Real.cos θ, p.2 + r * Real.sin θ⟩ := by
  have hcont : Continuous u := continuousOn_univ.mp hu.2.1
  refine ⟨(hcont.comp (Complex.equivRealProdCLM.symm.continuous)).upperSemicontinuous, ?_⟩
  intro p r hr
  have h := hu.le_intervalIntegral (c := ⟨p.1, p.2⟩) hr (Set.subset_univ _)
  convert h using 3
  funext θ
  apply congrArg u
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, mul_comm]

end Complex
