/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the structural causal model with frailty and effect modification:

* a non-vacuity witness with unit hazards, no frailty, no modifier and a uniform noise on `[0, 1]`,
  in which the cumulative hazard at time `t` is `t`, the causal hazard ratio of every level is `1`,
  the potential event time of noise `ω ∈ (0, 1)` is the crossing `-log ω`, and the regularity
  hypotheses on the individual hazards hold at every time;
* the same model with zero hazard, in which an individual with noise below `1` never has the event
  (the potential event time is `∞`);
* a randomized trial on a product space, with a fair coin assigning exposure `1` or `0` and
  hazard ratio `2` under exposure `1`: the exposure is independent of the latent variables and the
  noise, both arms have positive probability, and the regularity hypotheses hold in both arms. -/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio

namespace DomainsTest.Biology.Epidemiology.SurvivorSelectionHazardRatio

/-- The model with unit hazards on the uniform probability space `[0, 1]`: the noise is the
identity, the frailty, the modifier and the exposure are constant, and `f₀ = f₁ = 1`. -/
noncomputable def unitModel : FrailtySCM (volume[|Icc (0 : ℝ) 1]) ℝ ℝ ℝ where
  frailty := fun _ => 0
  modifier := fun _ => 0
  noise := id
  exposure := fun _ => 0
  baseline := fun _ _ => 1
  effect := fun _ _ _ => 1
  measurable_frailty := measurable_const
  measurable_modifier := measurable_const
  measurable_noise := measurable_id
  measurable_exposure := measurable_const
  measurable_baseline := measurable_const
  measurable_effect := fun _ => measurable_const
  baseline_nonneg := fun _ _ => zero_le_one
  effect_nonneg := fun _ _ _ => zero_le_one
  effect_zero := fun _ _ => rfl
  intervalIntegrable_hazard := fun _ _ _ _ _ => by simp
  noise_isUniform := HasLaw.id
  indepFun_latent_noise := indepFun_const_left _ _

-- With unit hazards, the cumulative hazard at time `t` is `t`.
example (a t ω : ℝ) : unitModel.cumulativeHazard a t ω = t := by
  simp [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, unitModel]

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance instIsProbabilityMeasureCondIccZeroOne : IsProbabilityMeasure (volume[|Icc (0 : ℝ) 1]) :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

-- Every exposure level has causal hazard ratio `1`.
example (a t : ℝ) : unitModel.causalHazardRatio a t = 1 := by
  simp [FrailtySCM.causalHazardRatio, FrailtySCM.individualHazard, unitModel]

-- The regularity hypotheses hold in this model at every time: the cumulative hazard `s ↦ s` has
-- right derivative `1`, the unit hazard, and the constant `1` is an envelope among survivors.
example (a t : ℝ) : unitModel.IsIndividualHazardAt a t := by
  refine Filter.Eventually.of_forall fun ω => ?_
  have h : (fun s => unitModel.cumulativeHazard a s ω) = id := by
    funext s
    simp [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, unitModel]
  rw [h]
  simpa [FrailtySCM.individualHazard, unitModel] using hasDerivWithinAt_id t (Ici t)

example (a t : ℝ) : unitModel.HasLocalHazardEnvelopeAt a t :=
  ⟨1, one_pos, fun _ => 1, integrable_const 1,
    Filter.Eventually.of_forall fun _ _ _ => by simp [FrailtySCM.individualHazard, unitModel]⟩

-- An individual with noise `ω ∈ (0, 1)` has the event at the crossing time `-log ω`.
example (a ω : ℝ) (h0 : 0 < ω) (h1 : ω < 1) :
    unitModel.potentialTime a ω = ENNReal.ofReal (-Real.log ω) := by
  have hcum : ∀ t, unitModel.cumulativeHazard a t ω = t := fun t => by
    simp [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, unitModel]
  have hnoise : unitModel.noise ω = ω := rfl
  have hpos : 0 < -Real.log ω := by
    have := Real.log_neg h0 h1
    linarith
  apply le_antisymm
  · refine iInf₂_le (-Real.log ω) ⟨hpos, ?_⟩
    rw [hcum, neg_neg, Real.exp_log h0, hnoise]
  · refine le_iInf₂ fun t ht => ENNReal.ofReal_le_ofReal ?_
    have h := ht.2
    rw [hcum, hnoise] at h
    have := (Real.le_log_iff_exp_le h0).2 h
    linarith

/-- The model with zero hazard: `unitModel` with `f₀ = 0`. -/
noncomputable def zeroModel : FrailtySCM (volume[|Icc (0 : ℝ) 1]) ℝ ℝ ℝ :=
  { unitModel with
    baseline := fun _ _ => 0
    measurable_baseline := measurable_const
    baseline_nonneg := fun _ _ => le_rfl
    intervalIntegrable_hazard := fun _ _ _ _ _ => by simp }

-- With zero hazard, an individual with noise below `1` never has the event.
example (a ω : ℝ) (h1 : ω < 1) : zeroModel.potentialTime a ω = ⊤ := by
  refine iInf₂_eq_top.2 fun t ht => absurd ht.2 ?_
  have hnoise : zeroModel.noise ω = ω := rfl
  simp only [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, hnoise, not_le]
  simp [zeroModel, h1]

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

/-- The product probability space of a uniform noise on `[0, 1]` and a fair coin. -/
noncomputable abbrev trialLaw : Measure (ℝ × Bool) := (volume[|Icc (0 : ℝ) 1]).prod coin

/-- A randomized trial: the noise is the first coordinate, a fair coin assigns exposure `1` or `0`,
there is no frailty or modifier, the baseline hazard is `1`, and exposure `1` doubles it. -/
noncomputable def trialModel : FrailtySCM trialLaw ℝ ℝ ℝ where
  frailty := fun _ => 0
  modifier := fun _ => 0
  noise := Prod.fst
  exposure := fun ω => if ω.2 then 1 else 0
  baseline := fun _ _ => 1
  effect := fun _ _ a => if a = 1 then 2 else 1
  measurable_frailty := measurable_const
  measurable_modifier := measurable_const
  measurable_noise := measurable_fst
  measurable_exposure := (measurable_of_finite fun b : Bool => if b then (1 : ℝ) else 0).comp
    measurable_snd
  measurable_baseline := measurable_const
  measurable_effect := fun _ => measurable_const
  baseline_nonneg := fun _ _ => zero_le_one
  effect_nonneg := fun _ _ a => by split_ifs <;> norm_num
  effect_zero := fun _ _ => by norm_num
  intervalIntegrable_hazard := fun _ _ _ _ _ => by simp
  noise_isUniform :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  indepFun_latent_noise := indepFun_const_left _ _

-- Randomization: the exposure is independent of the frailty, the modifier and the noise.
example : IndepFun trialModel.exposure
    (fun ω => (trialModel.frailty ω, trialModel.modifier ω, trialModel.noise ω)) trialLaw := by
  have hind : IndepFun (fun ω : ℝ × Bool => ω.2) (fun ω : ℝ × Bool => ω.1) trialLaw :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  exact hind.comp (φ := fun b : Bool => if b then (1 : ℝ) else 0)
    (ψ := fun x : ℝ => ((0 : ℝ), (0 : ℝ), x)) (measurable_of_finite _) (by fun_prop)

-- Both arms have positive probability.
example : trialLaw (trialModel.exposure ⁻¹' {1}) ≠ 0 := by
  have h : trialModel.exposure ⁻¹' {1} = Set.univ ×ˢ {true} := by
    ext ⟨x, b⟩
    cases b <;> simp [trialModel]
  rw [h, Measure.prod_prod, measure_univ, one_mul, coin, uniformOn_univ]
  simp

example : trialLaw (trialModel.exposure ⁻¹' {0}) ≠ 0 := by
  have h : trialModel.exposure ⁻¹' {0} = Set.univ ×ˢ {false} := by
    ext ⟨x, b⟩
    cases b <;> simp [trialModel]
  rw [h, Measure.prod_prod, measure_univ, one_mul, coin, uniformOn_univ]
  simp

-- The regularity hypotheses hold at every time, in both arms and at every level.
example (a t : ℝ) : trialModel.IsIndividualHazardAt a t := by
  refine Filter.Eventually.of_forall fun ω => ?_
  have h : (fun s => trialModel.cumulativeHazard a s ω) =
      fun s => s * (if a = 1 then 2 else 1) := by
    funext s
    simp [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, trialModel]
  rw [h]
  simpa [FrailtySCM.individualHazard, trialModel] using
    HasDerivWithinAt.mul_const (hasDerivWithinAt_id t (Ici t)) (if a = 1 then (2 : ℝ) else 1)

example (a t : ℝ) : trialModel.HasLocalHazardEnvelopeAt a t :=
  ⟨1, one_pos, fun _ => 2, integrable_const 2, Filter.Eventually.of_forall fun _ _ _ => by
    simp only [FrailtySCM.individualHazard, trialModel, one_mul]
    split_ifs <;> norm_num⟩

end DomainsTest.Biology.Epidemiology.SurvivorSelectionHazardRatio
