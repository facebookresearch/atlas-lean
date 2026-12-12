/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.LyapunovHittingBound
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability for the stopped martingale problem of a rank-one diffusion

The solution concept in this module specifies the law through its second-order generator. The
crossing event is over all real times, not just a bound at each deterministic time.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped NNReal

namespace ProbabilityTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω}

/-- For drift `b` and a single noise vector field `σ` on a real normed space, the spatial
second-order generator on a twice differentiable real observable `V` is
`DV(x)[b(x)] + D²V(x)[σ(x),σ(x)] / 2`. The derivatives use Lean's total Fréchet derivative.

Sources: B.-S. Chen and Y.-C. Wang, *BMC Bioinformatics* 7 (2006), 52, Eq. (8) and (A3),
<https://doi.org/10.1186/1471-2105-7-52>. -/
noncomputable def rankOneDiffusionGenerator (b σ : E → E) (V : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ V x (b x) + (1 / 2) * fderiv ℝ (fderiv ℝ V) x (σ x) (σ x)

/-- A strongly adapted solution in law from `x` of the **stopped martingale problem** for the
single-noise generator with drift `b` and diffusion vector `σ`: paths are almost surely
continuous, the initial value is almost surely `x`, and for every `C²` real observable `f`
and every sphere of radius `r > ‖x‖` about zero, `f(X(t∧τ)) − ∫₀^{t∧τ} Lf(X(s)) ds` is a
martingale for `F, μ`.
Here `τ` is the first time the continuous path reaches that sphere, infinite if it never does.
The time integrand is required to be integrable on `[0,t∧τ]` almost surely for each `t`;
`Lf = Df[b] + D²f[σ,σ]/2`. No uniqueness or existence assertion is part of the definition.

Sources: D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*
(Springer, 1979), Ch. 6 (martingale problems); the scalar-noise generator is Eq. (A3) of
B.-S. Chen and Y.-C. Wang, *BMC Bioinformatics* 7 (2006), 52. -/
def SolvesRankOneMartingaleProblem (b σ : E → E) (F : Filtration ℝ≥0 m) (μ : Measure Ω)
    (x : E) (X : ℝ≥0 → Ω → E) : Prop :=
  (∀ᵐ ω ∂μ, X 0 ω = x) ∧ (∀ᵐ ω ∂μ, Continuous fun t => X t ω) ∧ StronglyAdapted F X ∧
    ∀ r : ℝ, ‖x‖ < r → ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ T : ℝ≥0, ∀ᵐ ω ∂μ, IntervalIntegrable
        (fun s : ℝ => rankOneDiffusionGenerator b σ f (X s.toNNReal ω)) volume 0
        (hittingBtwn X (sphere (0 : E) r) 0 T ω).val) ∧
      Martingale (fun T ω => let τ := hittingBtwn X (sphere 0 r) 0 T ω
        f (X τ ω) - ∫ s in (0 : ℝ)..(τ : ℝ),
          rankOneDiffusionGenerator b σ f (X s.toNNReal ω)) F μ

/-- For a class `Sol x X` of stochastic processes started at `x`, stability in probability at
zero under the probability law `μ` means: for every radius `r > 0` and tolerance `ε > 0` there
is `δ > 0` such that every process in this class with `‖x‖ < δ` has probability at most `ε`
of having `‖X(t)‖ ≥ r` at some nonnegative real time `t`. The measure of the crossing event
is the outer measure, so the definition does not require its measurability separately.

Sources: R. Z. Khasminskii, *Stochastic Stability of Differential Equations*, 2nd ed., Ch. V. -/
def StableInProbabilityAtZero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Sol : E → (ℝ≥0 → Ω → E) → Prop) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : E, ‖x‖ < δ → ∀ X, Sol x X → (μ.toProbabilityMeasure {ω | ∃ t, r ≤ ‖X t ω‖} : ℝ) ≤ ε

/-- In a proper real normed space, let `μ` be a probability measure with filtration `F` and
let `b, σ` be drift and a single noise vector field. If `V` is `C²`, vanishes at zero, is
strictly positive elsewhere and satisfies `DV[b] + D²V[σ,σ]/2 ≤ 0` everywhere, zero is stable
in probability for solutions of the stopped martingale problem of this generator. The bound
holds for the probability of a path reaching or crossing the radius at *any* nonnegative time.

Sources: B.-S. Chen and Y.-C. Wang, *BMC Bioinformatics* 7 (2006), 52, Theorem 2, Eq. (8),
<https://doi.org/10.1186/1471-2105-7-52>; the stopped martingale formulation is used here. -/
theorem stableInProbabilityAtZero_of_generator_nonpos [ProperSpace E]
    {b σ : E → E} {V : E → ℝ} (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hV : ContDiff ℝ 2 V) (hV0 : V 0 = 0) (hpos : ∀ x ≠ 0, 0 < V x)
    (hL : ∀ x, rankOneDiffusionGenerator b σ V x ≤ 0) :
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem b σ F μ) := by
  intro r hr ε hε
  have hmin : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ sphere (0 : E) r, a ≤ V y := by
    by_cases h : (sphere (0 : E) r).Nonempty
    · obtain ⟨y, hy, hmin⟩ :=
        (isCompact_sphere (0 : E) r).exists_isMinOn h hV.continuous.continuousOn
      refine ⟨V y, hpos y ?_, fun z hz => hmin hz⟩
      rintro rfl
      exact hr.ne (by simpa [mem_sphere] using hy)
    · exact ⟨1, zero_lt_one, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨a, ha, haV⟩ := hmin
  obtain ⟨d, hd, hsmall⟩ := Metric.continuousAt_iff.mp (hV.continuous.continuousAt (x := 0))
    (a * ε) (mul_pos ha hε)
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro x hx X hsol
  obtain ⟨hzero, hpath, _, hmg⟩ := hsol
  have hxr := (lt_min_iff.mp hx).1
  let τ (T : ℝ≥0) := hittingBtwn X (sphere 0 r) 0 T
  let Y (T : ℝ≥0) (ω : Ω) := V (X (τ T ω) ω) - ∫ s in (0 : ℝ)..(τ T ω : ℝ),
    rankOneDiffusionGenerator b σ V (X s.toNNReal ω)
  have hY : Martingale Y F μ := (hmg r hxr V hV).2
  have hdom (T : ℝ≥0) (ω : Ω) : V (X (τ T ω) ω) ≤ Y T ω := by
    have hi : (∫ s in (0 : ℝ)..(τ T ω : ℝ),
        rankOneDiffusionGenerator b σ V (X s.toNNReal ω)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (τ T ω).coe_nonneg]
      exact integral_nonpos fun s => hL _
    dsimp only [Y]
    linarith only [hi]
  have hVnn (z : E) : 0 ≤ V z := by
    by_cases hz : z = 0
    · simp [hz, hV0]
    · exact (hpos z hz).le
  have hmean (T : ℝ≥0) : ∫ ω, Y T ω ∂μ ≤ V x := by
    have he := hY.setIntegral_eq (i := 0) (j := T) bot_le (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    rw [← he]
    have hτ (ω : Ω) : τ 0 ω = 0 := le_antisymm (hittingBtwn_le _) bot_le
    apply le_of_eq
    apply integral_eq_const
    filter_upwards [hzero] with ω hω
    simp [Y, hτ, hω]
  have hit := mul_measureReal_ever_hits_le_of_stopped_majorant hpath isClosed_sphere ha haV
    hY.integrable (fun T => ae_of_all _ fun ω => (hVnn _).trans (hdom T ω)) hdom hmean
  have hsub : {ω | ∃ t, r ≤ ‖X t ω‖} ≤ᵐ[μ] {ω | ∃ t, X t ω ∈ sphere (0 : E) r} := by
    filter_upwards [hzero, hpath] with ω hinit hcont
    rintro ⟨t, ht⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := t) bot_le
      hcont.norm.continuousOn (show r ∈ Icc ‖X 0 ω‖ ‖X t ω‖ from
        ⟨by simpa only [hinit] using hxr.le, ht⟩)
    exact ⟨s, by simpa only [mem_sphere, dist_zero_right] using hs⟩
  have hprob : μ.real {ω | ∃ t, r ≤ ‖X t ω‖} ≤ μ.real {ω | ∃ t, X t ω ∈ sphere (0 : E) r} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hvsmall := hsmall (x := x) (show dist x 0 < d by simpa using (lt_min_iff.mp hx).2)
  have hvlt : V x < a * ε := by simpa [hV0, Real.dist_eq, abs_of_nonneg (hVnn x)] using hvsmall
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left hprob ha.le).trans
    (hit.trans hvlt.le)) ha

end ProbabilityTheory
