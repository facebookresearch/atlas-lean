/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.MarkovChain.FeynmanKac
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Synchronous coupling of randomly switched population flows

The norm uses one common inner product in all environments. The pathwise estimate involves
an occupation integral. Its exponential moment, not the exponential of its expectation, is
computed by the tilted transition matrix. These give different notions of contraction.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal InnerProductSpace

namespace MarkovSwitchedODE

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A path starting at `x` is continuous on nonnegative time and has right derivative
`V (I t) (X t)` at each `t ≥ 0`. The right derivative uses the new field at a switching time.

Sources: Cloez, Dessalles, Genadot, Malrieu, Marguet and Yvinec, *Probabilistic and Piecewise
Deterministic Models in Biology*, arXiv:1706.09163v1, §1, (1.1). -/
def IsTrajectory (V : ι → E → E) (I : ℝ → ι) (x : E) (X : ℝ → E) : Prop :=
  X 0 = x ∧ ContinuousOn X (Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt X (V (I t) (X t)) (Ici t) t

/-- On a finite set of environments, let `I` be a measurable path locally constant to the
right at every nonnegative time. Suppose that in every environment and for all `u,v`,
`⟪u-v,Vᵢ(u)-Vᵢ(v)⟫ ≤ -ρᵢ ‖u-v‖²`. For two continuous trajectories starting at `x,y`
with the prescribed right derivatives under the same `I`, their distance at `t ≥ 0` is at
most `exp(-∫₀ᵗ ρ(Iₛ) ds) ‖x-y‖`. Rates need not be nonnegative.

Sources: Cloez et al., arXiv:1706.09163v1, §1.3, (1.5); the integrated norm estimate
is derived here by applying an integrating factor to the squared distance. -/
theorem synchronous_distance_le [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {V : ι → E → E} {ρ : ι → ℝ} {I : ℝ → ι} (hm : Measurable I)
    (hr : ∀ s, 0 ≤ s → ∀ᶠ u in 𝓝[≥] s, I u = I s)
    (hV : ∀ i u v, ⟪u - v, V i u - V i v⟫_ℝ ≤ -ρ i * ‖u - v‖ ^ 2)
    {x y : E} {X Y : ℝ → E} (hX : IsTrajectory V I x X) (hY : IsTrajectory V I y Y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - Y t‖ ≤ Real.exp (-(∫ s in 0..t, ρ (I s))) * ‖x - y‖ := by
  let := Fintype.ofFinite ι
  let A (s : ℝ) := ∫ u in 0..s, ρ (I u)
  have hm' : Measurable fun s => ρ (I s) := (measurable_of_finite ρ).comp hm
  have hi (a b : ℝ) : IntervalIntegrable (fun s => ρ (I s)) volume a b :=
    intervalIntegrable_iff.mpr (.of_bound measure_Ioc_lt_top hm'.aestronglyMeasurable
      (∑ i, ‖ρ i‖) (.of_forall fun s =>
        Finset.single_le_sum (fun i _ => norm_nonneg (ρ i)) (Finset.mem_univ (I s))))
  have hA : Continuous A := intervalIntegral.continuous_primitive hi 0
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt A (ρ (I s)) (Ici s) s := by
    apply intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi s) (hi 0 s)
      hm'.aestronglyMeasurable.stronglyMeasurableAtFilter
    exact (continuousWithinAt_const.congr_of_eventuallyEq
      ((hr s hs).mono fun _ h => congrArg ρ h) rfl).mono Ioi_subset_Ici_self
  let G (s : ℝ) := Real.exp (2 * A s) * ‖X s - Y s‖ ^ 2
  have hG : ContinuousOn G (Icc 0 t) := (hA.continuousOn.const_mul 2).rexp.mul
    (((hX.2.1.sub hY.2.1).mono Icc_subset_Ici_self).norm.pow 2)
  let D (s : ℝ) := Real.exp (2 * A s) * (2 * ρ (I s)) * ‖X s - Y s‖ ^ 2 +
    Real.exp (2 * A s) * (2 * ⟪X s - Y s, V (I s) (X s) - V (I s) (Y s)⟫_ℝ)
  have hD (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt G (D s) (Ici s) s := by
    exact (((hd s hs.1).const_mul 2).exp.mul ((hX.2.2 s hs.1).sub (hY.2.2 s hs.1)).norm_sq)
  have hle (s : ℝ) (_ : s ∈ Ico 0 t) : D s ≤ 0 := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (hV (I s) (X s) (Y s)) (Real.exp_pos (2 * A s)).le]
  have h := image_le_of_deriv_right_le_deriv_boundary hG hD (B := fun _ => G 0)
    (B' := fun _ => 0) le_rfl continuousOn_const (fun s _ => hasDerivWithinAt_const s _ _) hle
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  change Real.exp (2 * A t) * ‖X t - Y t‖ ^ 2 ≤ G 0 at h
  simp only [G, A, intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul,
    hX.1, hY.1] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← neg_add, ← two_mul, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- For common-environment trajectories in a real inner product space driven by a finite chain
with generator `Q`, assume the one-sided bounds `⟪u-v,Vᵢ(u)-Vᵢ(v)⟫ ≤ -ρᵢ ‖u-v‖²`. Fix
`p > 0` such that every complex eigenvalue of `Q + diag(-pρ)` has negative real part. Then
there are `C,γ > 0` independent of initial positions `x,y` and environment `i` such that
the expected `p`th power of the separation at every `t ≥ 0` is at most
`C exp(-γt) ‖x-y‖ᵖ`. At the observation time `t`, the scalar `‖X(t)-Y(t)‖ᵖ` is assumed
a.e. strongly measurable under the chain's input law. Almost surely the paths start at `x,y`,
are continuous on nonnegative time, and have the prescribed right derivatives with the same driver.

Sources: derived here from Cloez et al., arXiv:1706.09163v1, §1.1 (proof of Lemma 1.1)
and §1.3 (1.5), using the pathwise norm bound and Feynman–Kac. -/
theorem synchronous_moment_decay {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {ρ : ι → ℝ}
    {V : ι → E → E} (hV : ∀ i u v, ⟪u - v, V i u - V i v⟫_ℝ ≤ -ρ i * ‖u - v‖ ^ 2)
    {p : ℝ} (hp : 0 < p) (h : (Q + Matrix.diagonal (fun j => -p * ρ j)).IsHurwitz) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (i : ι) (x y : E)
      (X Y : (ℕ → (ι → ι) × ℝ) → ℝ → E) (t : ℝ≥0),
      AEStronglyMeasurable (fun ω => ‖X ω t - Y ω t‖ ^ p) (ctmcInputMeasure hQ) →
      (∀ᵐ ω ∂ctmcInputMeasure hQ,
        IsTrajectory V (fun s => ctmcPath Q i ω s.toNNReal) x (X ω) ∧
        IsTrajectory V (fun s => ctmcPath Q i ω s.toNNReal) y (Y ω)) →
      (∫ ω, ‖X ω t - Y ω t‖ ^ p ∂ctmcInputMeasure hQ) ≤
        C * Real.exp (-(γ * t)) * ‖x - y‖ ^ p := by
  let a (j : ι) := -p * ρ j
  obtain ⟨C, γ, hC, hγ, H⟩ := hQ.occupation_decay_of_hurwitz a h
  refine ⟨C, γ, hC, hγ, fun i x y X Y t hm hXY => ?_⟩
  let W (ω : ℕ → (ι → ι) × ℝ) := Real.exp (∫ s in (0 : ℝ)..t, a (ctmcPath Q i ω s.toNNReal))
  have hmeas : Measurable W := by
    have m : Measurable fun z : ℝ × (ℕ → (ι → ι) × ℝ) => a (ctmcPath Q i z.2 z.1.toNNReal) :=
      (measurable_of_finite a).comp ((measurable_ctmcPath_uncurry i).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
    simp only [W, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
    exact (m.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 (t : ℝ)))).measurable.exp
  have hW : Integrable W (ctmcInputMeasure hQ) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp ((∑ j, ‖a j‖) * t))
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg t.2] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun s => a (ctmcPath Q i ω s.toNNReal)) (C := ∑ j, ‖a j‖)
        (fun s _ => Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ _))
  have bd : ∀ᵐ ω ∂ctmcInputMeasure hQ, ‖X ω t - Y ω t‖ ^ p ≤ W ω * ‖x - y‖ ^ p := by
    filter_upwards [hXY] with ω hω
    have d := synchronous_distance_le (I := fun s => ctmcPath Q i ω s.toNNReal)
      (t := (t : ℝ)) ((measurable_ctmcPath_uncurry (Q := Q) i).comp
      (continuous_real_toNNReal.measurable.prodMk measurable_const))
      (fun s _ => ctmcPath_eventuallyEq_right Q i ω s) hV hω.1 hω.2 t.2
    have b := Real.rpow_le_rpow (norm_nonneg _) d hp.le
    rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul] at b
    change _ ≤ Real.exp (∫ s in (0 : ℝ)..(t : ℝ), -p * ρ (ctmcPath Q i ω s.toNNReal)) * _
    rw [intervalIntegral.integral_const_mul]
    rw [neg_mul, mul_comm p]
    simpa only [neg_mul] using b
  have hi := hW.mul_const (‖x - y‖ ^ p)
  have hxy := hi.mono' hm (bd.mono fun ω hb => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hb)
  calc _ ≤ ∫ ω, W ω * ‖x - y‖ ^ p ∂ctmcInputMeasure hQ := integral_mono_ae hxy hi bd
    _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (H i t)
                  (Real.rpow_nonneg (norm_nonneg _) _)

end MarkovSwitchedODE
