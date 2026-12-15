/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonStoppingLine
public import MathlibExt.Probability.Process.ReactionPathMeasurable
public import MathlibExt.Probability.Process.IntegratedIntensityClock
import Mathlib.MeasureTheory.Integral.Prod

/-! # Joint evaluation and measurable reaction clock readings -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory

/-- **Jointly measurable càdlàg path evaluation.** Give the space of $\mathbb R^d$-valued
càdlàg paths on $[0,\infty)$ the J1 Borel σ-algebra and the time half-line its usual Borel
σ-algebra. The evaluation map $(x,t)\mapsto x(t)$ into $\mathbb R^d$ with its Borel σ-algebra
is measurable for the product σ-algebra.

Source: derived here by approaching the evaluation time from the right on dyadic grids. -/
theorem measurable_reactionPath_eval_time {d : ℕ} :
    Measurable (fun p : ReactionPath d × ℝ≥0 ↦ p.1 p.2) := by
  let f (n : ℕ) (p : ReactionPath d × ℝ≥0) :=
    p.1 (IsPoissonProcess.gridTime n (IsPoissonProcess.upperIndex n p.2))
  apply measurable_of_tendsto_metrizable (f := f)
  · intro n
    let cut (p : ReactionPath d × ℝ≥0) := IsPoissonProcess.upperIndex n p.2
    have hc : Measurable cut := (PoissonStoppingLine.measurable_upperIndex n).comp measurable_snd
    exact measurable_select_countable cut
      (fun j p ↦ p.1 (IsPoissonProcess.gridTime n j))
      (fun j ↦ hc (measurableSet_singleton j))
      (fun j ↦ (measurable_reactionPath_eval (IsPoissonProcess.gridTime n j)).comp measurable_fst)
  · apply tendsto_pi_nhds.mpr
    intro p
    have ht := IsPoissonProcess.tendsto_gridTime_upperIndex p.2
    have hle : ∀ᶠ n in atTop,
        IsPoissonProcess.gridTime n (IsPoissonProcess.upperIndex n p.2) ∈ Ici p.2 :=
      Eventually.of_forall fun n ↦ (IsPoissonProcess.upperIndex_le_iff n _ _).mp le_rfl
    have hr : Tendsto p.1.toFun (𝓝[Ici p.2] p.2) (𝓝 (p.1 p.2)) :=
      (isRightContinuous_iff_continuousWithinAt_Ici.mp p.1.cadlag.isRightContinuous) p.2
    exact hr.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hle⟩)

/-- **Measurability of an integrated rate along a jointly measurable process.** Let
$X:\Omega\times[0,\infty)\to E$ be jointly measurable and $r:E\to[0,\infty)$ measurable,
where $\Omega$ and $E$ are measurable spaces. For any fixed $s,t\geq 0$, the nonnegative
clock reading $\omega\mapsto\int_{(s,t]}r(X(\omega,v))\,dv$ is measurable. The reading
is zero for $t\leq s$ or when the integrand is not Lebesgue integrable on the interval.

Source: derived here from measurability of a parameterized integral. -/
theorem measurable_intensityClock_of_eval {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : Ω → ℝ≥0 → E} (hX : Measurable (Function.uncurry X)) {rate : E → ℝ≥0}
    (hRate : Measurable rate) (s t : ℝ≥0) :
    Measurable (fun ω ↦ intensityClock (rate ∘ X ω) s t) := by
  let f (ω : Ω) (v : ℝ) := (rate (X ω v.toNNReal) : ℝ)
  have hf : Measurable (Function.uncurry f) :=
    NNReal.continuous_coe.measurable.comp (hRate.comp (hX.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
  have h : Measurable (fun ω ↦ ∫ v, f ω v ∂volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
    (hf.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (s : ℝ) (t : ℝ)))).measurable
  exact measurable_real_toNNReal.comp h

-- Measurability of an accumulated reaction clock. For a measurable state-dependent rate and a
-- measurable random càdlàg path, integrating the rate along the path up to a fixed time produces
-- a measurable clock reading.
--
-- Source: derived here from joint path evaluation and measurability of a parameterized integral.
theorem measurable_reaction_intensityClock {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → ReactionPath d} (hX : Measurable X) {rate : (Fin d → ℝ) → ℝ≥0}
    (hRate : Measurable rate) (s t : ℝ≥0) :
    Measurable (fun ω ↦ intensityClock (rate ∘ (X ω).toFun) s t) := by
  have h : Measurable (fun p : Ω × ℝ≥0 ↦ X p.1 p.2) :=
    measurable_reactionPath_eval_time.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  exact measurable_intensityClock_of_eval (X := fun ω ↦ (X ω).toFun) h hRate s t

end ProbabilityTheory.ReactionTimeChange
