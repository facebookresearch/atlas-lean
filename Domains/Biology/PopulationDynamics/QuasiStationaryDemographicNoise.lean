/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic drift and concentration at extinction

The two independent driving noises contribute additively to the local variance. For the
zero-demographic-noise limit, applying the generator to the log of population size gives a
finite drift at low density, even though the log itself is singular at zero. The weak limit
at extinction lives on the closed half-line, not on the interior supporting the QSDs.

## References

* A. Hening, W. Qi, Z. Shen and Y. Yi, *Population dynamics under demographic and environmental
  stochasticity*, Ann. Appl. Probab. 34 (2024), 5615–5663, doi:10.1214/24-AAP2101.
  Equation and theorem numbers below are from arXiv:2207.08883v2.
-/

@[expose] public section

namespace PopulationDiffusion

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

/-- For environmental amplitude `σ(x)`, demographic variance `a(x) ≥ 0`, and real intensity
`ε`, the independent noises have total local variance `ε² a(x) + σ(x)²`. The formula is
defined algebraically for all real coefficient values.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.1) and (2.3). -/
noncomputable def localVariance (σ a : ℝ → ℝ) (ε x : ℝ) : ℝ := ε ^ 2 * a x + σ x ^ 2

/-- For real drift `b`, environmental coefficient `σ`, demographic variance `a`, and intensity
`ε`, the differential expression at `x` is `(ε² a(x) + σ(x)²) f''(x)/2 + b(x) f'(x)`.
On the positive half-line this is the generator on twice differentiable test functions for
independent Brownian noises of amplitudes `σ` and `ε √a`, with `a ≥ 0`.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.1) and (2.3). -/
noncomputable def generator (b σ a : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  localVariance σ a ε x * deriv (deriv f) x / 2 + b x * deriv f x

/-- For `x > 0`, the log-density drift is `b(x)/x − ((σ(x)/x)² + ε² a(x)/x²)/2`.
The coefficients and intensity are real; no derivatives of the coefficients enter this formula.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3), using `f = log`. -/
theorem generator_log (b σ a : ℝ → ℝ) (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    generator b σ a ε Real.log x = b x / x - ((σ x / x) ^ 2 + ε ^ 2 * a x / x ^ 2) / 2 := by
  have h₂ : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
    rw [Real.deriv_log']
    exact (hasDerivAt_inv hx.ne').deriv
  rw [generator, localVariance, h₂, Real.deriv_log]
  field_simp [hx.ne']
  ring

private theorem tendsto_ratio_right {f : ℝ → ℝ} {d : ℝ} (h₀ : f 0 = 0)
    (hd : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 d) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).1
    (hd.mono Ioi_subset_Ici_self)
  simpa only [slope_fun_def_field, h₀, sub_zero] using h

/-- If `b(0) = σ(0) = 0` and `b, σ` have right derivatives `β, s` at zero, then the log
population drift at demographic intensity zero tends to `β − |s|²/2` from positive densities.
This limit uses neither the sign of the growth rate nor differentiability on the negative axis.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3)–(2.5). -/
theorem tendsto_environmental_logDrift {b σ : ℝ → ℝ} (a : ℝ → ℝ) {β s : ℝ}
    (hb₀ : b 0 = 0) (hσ₀ : σ 0 = 0)
    (hb : HasDerivWithinAt b β (Ici 0) 0) (hσ : HasDerivWithinAt σ s (Ici 0) 0) :
    Tendsto (generator b σ a 0 Real.log) (𝓝[>] 0) (𝓝 (β - |s| ^ 2 / 2)) := by
  have h := (tendsto_ratio_right hb₀ hb).sub
    (((tendsto_ratio_right hσ₀ hσ).pow 2).div_const 2)
  rw [sq_abs]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [generator_log b σ a 0 (show 0 < x from hx)]

/-- If the drift and environmental noise both vanish at `x`, then at zero demographic
intensity the generator annihilates every test function there, for arbitrary `a`.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3)–(2.4). -/
theorem generator_zero_of_common_zero {b σ : ℝ → ℝ} (a f : ℝ → ℝ) {x : ℝ}
    (hb : b x = 0) (hσ : σ x = 0) : generator b σ a 0 f x = 0 := by
  simp [generator, localVariance, hb, hσ]

/-- For a family of population probability laws on `[0,∞)`, weak convergence to the Dirac
mass at zero is equivalent to vanishing integrals for every bounded continuous real-valued
function that vanishes at zero, as the positive parameter tends to zero.
Sources: The test-function criterion in Hening, Qi, Shen and Yi, arXiv:2207.08883v2,
Theorem A(1); the equivalence with weak convergence is derived here by centering each test. -/
theorem tendsto_extinction_iff (μ : ℝ → ProbabilityMeasure ℝ≥0) :
    Tendsto μ (𝓝[>] 0) (𝓝 (diracProba 0)) ↔
      ∀ f : ℝ≥0 →ᵇ ℝ, f 0 = 0 →
        Tendsto (fun ε => ∫ x, f x ∂(μ ε : Measure ℝ≥0)) (𝓝[>] 0) (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f hf
    simpa [diracProba, hf] using h f
  · intro h f
    have hc := h (f + BoundedContinuousFunction.const _ (-(f 0))) (by simp)
    simp only [BoundedContinuousFunction.integral_add_const, probReal_univ, one_smul] at hc
    simpa [diracProba] using hc.add_const (f 0)

/-- Assume the QSD survival probabilities `S ε t` equal `exp (−rate(ε) t)` for every finite
nonnegative `t` at all sufficiently small positive intensities, and `rate(ε) → 0` as `ε ↓ 0`.
Then survival tends to one at each fixed finite nonnegative time, not necessarily uniformly
in time.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.2) and Theorem B. -/
theorem tendsto_qsdSurvival {S : ℝ → ℝ≥0 → ℝ} {rate : ℝ → ℝ}
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, S ε t = Real.exp (-rate ε * t))
    (hrate : Tendsto rate (𝓝[>] 0) (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun ε => S ε t) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (hrate.neg.mul_const (t : ℝ))
  have hlim : Tendsto (fun ε => Real.exp (-rate ε * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using h
  apply hlim.congr'
  filter_upwards [hS] with ε hε using (hε t).symm

/-- The coefficient conditions (H) on the nonnegative half-line. The drift is `C¹`, vanishes at
zero, has positive right derivative there and is eventually bounded above by a negative constant.
The environmental coefficient is `C²`, vanishes at zero and has nonzero right derivative there.
The demographic variance is `C²`, vanishes at zero, has positive right derivative there and is
positive on the interior. At infinity `a/σ²` is bounded above, `b/|σ|` and `xb/σ²` tend to minus
infinity, and `(σ²/|b|) max(a'/a, |σ'|/|σ|)` and `(σ²/b²) max(a'', (σ²)'', |b'|)` tend to zero.
Both expressions are nonnegative, so these limits are equivalent to the stated zero upper limits.
Derivatives at zero are from the right. The extensions on negative arguments are immaterial.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, §2, (H)(1)–(4). -/
def SatisfiesCoefficientHypotheses (b σ a : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 b (Ici 0) ∧ b 0 = 0 ∧ 0 < derivWithin b (Ici 0) 0 ∧
  (∃ c < (0 : ℝ), ∀ᶠ x in atTop, b x ≤ c) ∧
  ContDiffOn ℝ 2 σ (Ici 0) ∧ σ 0 = 0 ∧ derivWithin σ (Ici 0) 0 ≠ 0 ∧
  ContDiffOn ℝ 2 a (Ici 0) ∧ a 0 = 0 ∧ 0 < derivWithin a (Ici 0) 0 ∧
  (∀ x > 0, 0 < a x) ∧ (∃ C : ℝ, ∀ᶠ x in atTop, a x / σ x ^ 2 ≤ C) ∧
  Tendsto (fun x => b x / |σ x|) atTop atBot ∧
  Tendsto (fun x => x * b x / σ x ^ 2) atTop atBot ∧
  Tendsto (fun x => σ x ^ 2 / |b x| * max (deriv a x / a x) (|deriv σ x| / |σ x|))
    atTop (𝓝 0) ∧
  Tendsto (fun x => σ x ^ 2 / b x ^ 2 * max (deriv (deriv a) x)
    (max (deriv (deriv fun y => σ y ^ 2) x) |deriv b x|)) atTop (𝓝 0)

/-- A stationary solution of the environmental diffusion in martingale form. On the filtered
probability space `(P,F)`, `X` is adapted and almost surely has continuous nonnegative paths
absorbed at zero. Every time marginal equals `ν`, and the law of the entire coordinate process
is unchanged by every nonnegative time shift. For each compactly supported `C²` test function,
subtracting its initial value and the time integral of the environmental generator gives a
martingale. The joint-law condition uses the product σ-algebra on time-indexed coordinates.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3)–(2.4) and Proposition 3.1;
the generator martingale formulation and shift-invariance conditions are written out here. -/
def IsStationaryEnvironmentalSolution {Ω : Type*} [m : MeasurableSpace Ω] (b σ : ℝ → ℝ)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Adapted F X ∧
  (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ (∀ t, 0 ≤ X t ω) ∧
    ∀ s t, s ≤ t → X s ω = 0 → X t ω = 0) ∧
  (∀ t, P.map (X t) = ν) ∧
  (∀ h, P.map (fun ω t => X (t + h) ω) = P.map (fun ω t => X t ω)) ∧
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    Martingale (fun (t : ℝ≥0) ω => f (X t ω) - f (X 0 ω) -
      ∫ u in (0 : ℝ)..(t : ℝ), generator b σ 0 0 f (X u.toNNReal ω)) F P

private theorem polynomial_tail_bounds (x : ℝ) (hx : 2 ≤ x) :
    let b := x - x ^ 4
    let s := x * (1 - x)
    b ≤ -1 ∧ x / s ^ 2 ≤ 1 ∧ b / |s| ≤ -x ∧ x * b / s ^ 2 ≤ -x ∧
      (0 ≤ s ^ 2 / |b| * max (1 / x) (|1 - 2 * x| / |s|) ∧
        s ^ 2 / |b| * max (1 / x) (|1 - 2 * x| / |s|) ≤ 2 / x) ∧
      (0 ≤ s ^ 2 / b ^ 2 * max 0 (max (12 * x ^ 2 - 12 * x + 2) |1 - 4 * x ^ 3|) ∧
        s ^ 2 / b ^ 2 * max 0 (max (12 * x ^ 2 - 12 * x + 2) |1 - 4 * x ^ 3|) ≤ 4 / x) := by
  dsimp only
  let q := x ^ 2 + x + 1
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : x * (1 - x) = -(x * (x - 1)) := by ring
  have hb : x - x ^ 4 = -(x * (x - 1) * q) := by dsimp [q]; ring
  have hp := mul_pos hx₀ hx₁
  have hpq := mul_pos hp hq
  have hd : |1 - 2 * x| = 2 * x - 1 := by rw [abs_of_neg (by linarith), neg_sub]
  have hc : 0 ≤ (x - 1) ^ 3 := pow_nonneg hx₁.le _
  have hd' : |1 - 4 * x ^ 3| = 4 * x ^ 3 - 1 := by
    rw [abs_of_neg (by nlinarith [sq_nonneg x]), neg_sub]
  have hm : max (1 / x) (|1 - 2 * x| / |x * (1 - x)|) =
      (2 * x - 1) / (x * (x - 1)) := by
    rw [hd, hs, abs_neg, abs_of_pos hp, max_eq_right]
    apply (div_le_div_iff₀ hx₀ hp).2
    nlinarith [sq_nonneg x]
  have hm' : max 0 (max (12 * x ^ 2 - 12 * x + 2) |1 - 4 * x ^ 3|) = 4 * x ^ 3 - 1 := by
    rw [hd', max_eq_right (by nlinarith : 12 * x ^ 2 - 12 * x + 2 ≤ 4 * x ^ 3 - 1),
      max_eq_right (by nlinarith [sq_nonneg x] : 0 ≤ 4 * x ^ 3 - 1)]
  rw [hm, hm', hs, hb]
  simp only [abs_neg, abs_of_pos hp, abs_of_pos hpq, neg_sq]
  have e₁ : x / (x * (x - 1)) ^ 2 = 1 / (x * (x - 1) ^ 2) := by
    field_simp
  have e₂ : -(x * (x - 1) * q) / (x * (x - 1)) = -q := by field_simp
  have e₃ : x * -(x * (x - 1) * q) / (x * (x - 1)) ^ 2 = -q / (x - 1) := by
    field_simp
  have e₄ : (x * (x - 1)) ^ 2 / (x * (x - 1) * q) * ((2 * x - 1) / (x * (x - 1))) =
      (2 * x - 1) / q := by field_simp
  have e₅ : (x * (x - 1)) ^ 2 / (x * (x - 1) * q) ^ 2 * (4 * x ^ 3 - 1) =
      (4 * x ^ 3 - 1) / q ^ 2 := by field_simp
  rw [e₁, e₂, e₃, e₄, e₅, ← hb]
  have hc₄ : 0 ≤ (x - 2) ^ 4 := by positivity
  have hc₃ : 0 ≤ (x - 2) ^ 3 := pow_nonneg (sub_nonneg.mpr hx) _
  have hc₂ : 0 ≤ (x - 2) ^ 2 := sq_nonneg _
  dsimp [q] at *
  refine ⟨by nlinarith, (div_le_iff₀ (mul_pos hx₀ (sq_pos_of_pos hx₁))).2 (by nlinarith),
    by nlinarith, (div_le_iff₀ hx₁).2 (by nlinarith), ⟨div_nonneg (by linarith) hq.le,
      (div_le_div_iff₀ hq hx₀).2 (by nlinarith)⟩, ⟨div_nonneg (by nlinarith) (sq_nonneg _),
      (div_le_div_iff₀ (sq_pos_of_pos hq) hx₀).2 (by nlinarith [pow_nonneg hx₀.le 3])⟩⟩

private theorem counterexample_derivatives :
    deriv (fun x : ℝ => x - x ^ 4) = (fun x => 1 - 4 * x ^ 3) ∧
    deriv (fun x : ℝ => x * (1 - x)) = (fun x => 1 - 2 * x) ∧
    deriv (deriv fun x : ℝ => (x * (1 - x)) ^ 2) = (fun x => 12 * x ^ 2 - 12 * x + 2) := by
  have h : deriv (fun x : ℝ => (x * (1 - x)) ^ 2) = (fun x => 4 * x ^ 3 - 6 * x ^ 2 + 2 * x) := by
    funext x
    simp (disch := fun_prop)
    ring
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> funext x
  · simp (disch := fun_prop)
  · simp (disch := fun_prop)
    ring
  · simp (disch := fun_prop)
    ring

private theorem counterexample_coefficients :
    SatisfiesCoefficientHypotheses (fun x => x - x ^ 4) (fun x => x * (1 - x)) id ∧
    derivWithin (fun x : ℝ => x - x ^ 4) (Ici 0) 0 = 1 ∧
    derivWithin (fun x : ℝ => x * (1 - x)) (Ici 0) 0 = 1 := by
  obtain ⟨hd, hs, hss⟩ := counterexample_derivatives
  have ud : UniqueDiffWithinAt ℝ (Ici 0) (0 : ℝ) := uniqueDiffOn_Ici _ _ le_rfl
  have hb : derivWithin (fun x : ℝ => x - x ^ 4) (Ici 0) 0 = 1 := by
    rw [DifferentiableAt.derivWithin (by fun_prop) ud, hd]; norm_num
  have hσ : derivWithin (fun x : ℝ => x * (1 - x)) (Ici 0) 0 = 1 := by
    rw [DifferentiableAt.derivWithin (by fun_prop) ud, hs]; norm_num
  refine ⟨?_, hb, hσ⟩
  unfold SatisfiesCoefficientHypotheses
  rw [hb, hσ, hd, hs, hss]
  simp only [deriv_id', deriv_const, id_eq]
  have ev := (eventually_ge_atTop (2 : ℝ)).mono fun x hx => polynomial_tail_bounds x hx
  refine ⟨by fun_prop, by norm_num, zero_lt_one, ⟨-1, by norm_num, ev.mono fun _ h => h.1⟩,
    by fun_prop, by norm_num, one_ne_zero, by fun_prop, trivial, ?_, fun _ h => h,
    ⟨1, ev.mono fun _ h => h.2.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [DifferentiableAt.derivWithin (by fun_prop) ud, deriv_id]; norm_num
  · apply tendsto_atBot.mpr
    intro c
    filter_upwards [ev, eventually_ge_atTop (-c)] with x hx hc
    exact hx.2.2.1.trans (by linarith)
  · apply tendsto_atBot.mpr
    intro c
    filter_upwards [ev, eventually_ge_atTop (-c)] with x hx hc
    exact hx.2.2.2.1.trans (by linarith)
  · apply squeeze_zero' (ev.mono fun _ h => h.2.2.2.2.1.1) (ev.mono fun _ h => h.2.2.2.2.1.2)
    exact tendsto_const_nhds.div_atTop tendsto_id
  · apply squeeze_zero' (ev.mono fun _ h => h.2.2.2.2.2.1) (ev.mono fun _ h => h.2.2.2.2.2.2)
    exact tendsto_const_nhds.div_atTop tendsto_id

/-- **An interior absorbing point despite positive growth at zero.** On the nonnegative
half-line set `b(x) = x − x⁴`, `σ(x) = x(1 − x)` and `a(x) = x`. They satisfy all of (H),
including the five tail conditions. Their right derivatives give `Λ₀ = 1/2 > 0`, yet
`b(1) = σ(1) = 0`. With zero demographic intensity the constant path at one is a stationary
solution of the generator martingale problem, with every marginal the Dirac mass at one.
That interior stationary probability is not absolutely continuous with respect to Lebesgue
measure. Thus (H) as displayed does not exclude a singular interior stationary law.
Sources: Counterexample derived here to the implication in Hening, Qi, Shen and Yi,
arXiv:2207.08883v2, §2, (H), (2.4)–(2.6) and Proposition 3.1(2). -/
theorem interiorAbsorptionCounterexample :
    let b := fun x : ℝ => x - x ^ 4
    let σ := fun x : ℝ => x * (1 - x)
    let a : ℝ → ℝ := id
    let growth := derivWithin b (Ici 0) 0 - |derivWithin σ (Ici 0) 0| ^ 2 / 2
    SatisfiesCoefficientHypotheses b σ a ∧ growth = 1 / 2 ∧ 0 < growth ∧
      b 1 = 0 ∧ σ 1 = 0 ∧
      IsStationaryEnvironmentalSolution b σ
        (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
        (Measure.dirac ()) (fun _ _ => 1) (Measure.dirac 1) ∧
      ¬ (Measure.dirac (1 : ℝ) ≪ volume) := by
  dsimp only
  obtain ⟨hH, hb, hσ⟩ := counterexample_coefficients
  refine ⟨hH, by norm_num [hb, hσ], by norm_num [hb, hσ], by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨inferInstance, adapted_const _ _, ?_, ?_, fun _ => rfl, ?_⟩
    · simp [continuous_const]
    · intro t
      simp
    · intro f _ _
      simpa [generator, localVariance] using
        (martingale_const (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
          (Measure.dirac ()) (0 : ℝ))
  · intro h
    have bad := h (s := ({1} : Set ℝ)) (by simp)
    simp at bad

end PopulationDiffusion
