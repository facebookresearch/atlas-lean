/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Exponential

/-!
# Tests for the two-compartment drug-sanctuary model

Concrete checks of `Domains.Biology.CancerGenomics.DrugSanctuaryBranching` for the parameters
`β = (1, 1)`, `α = (1/2, 3/4)`, `D = (0, 1)`, `IC₅₀ = 1`, `ρ = 2`, `m = 1`, `s = 1/10`,
`v = 1/4`, `u = 1/10`: the four division rates, the death rates, mutation probabilities and
daughter types, the backward field at two vectors, an explicit solution of the backward equations
for a death-only model and a curve that is no solution, the event rates and successors from one
sensitive sanctuary cell, the death probability `2/7` of the first step under `stepLaw`, a path
of `population` that discriminates the holding rate, the generating functions at time `0` and at
`X = 1`, and `p_s` and `T̄_r` for `G(t) = 1/2 + e^{-t}/2`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranching

open MeasureTheory Filter Topology Set
open MathlibExt.Probability.Process
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching

/-! ### Cell types and parameters -/

example : Fintype.card CellType = 4 := rfl

/-- Test parameters. -/
noncomputable def P₀ : Params where
  β := ![1, 1]
  α := ![1 / 2, 3 / 4]
  D := ![0, 1]
  ic50 := 1
  ρ := 2
  m := 1
  s := 1 / 10
  v := 1 / 4
  u := 1 / 10

/-- The test parameters lie in the ranges of `Params.IsValid`. -/
theorem hP₀ : P₀.IsValid where
  β_nonneg j := by fin_cases j <;> simp [P₀]
  α_nonneg j := by fin_cases j <;> norm_num [P₀]
  D_nonneg j := by fin_cases j <;> norm_num [P₀]
  D_lt := by norm_num [P₀]
  ic50_pos := by norm_num [P₀]
  one_lt_ρ := by norm_num [P₀]
  m_pos := by norm_num [P₀]
  s_nonneg := by norm_num [P₀]
  s_lt_one := by norm_num [P₀]
  v_nonneg := by norm_num [P₀]
  u_nonneg := by norm_num [P₀]
  u_le_one := by norm_num [P₀]

/-- Parameters with `ρ = 1` are not in the ranges of `Params.IsValid`. -/
example : ¬ ({ P₀ with ρ := 1 } : Params).IsValid := fun h => by
  have := h.one_lt_ρ
  norm_num at this

/-- Parameters with `D_0 = D_1` are not in the ranges of `Params.IsValid`. -/
example : ¬ ({ P₀ with D := ![1, 1] } : Params).IsValid := fun h => by
  have := h.D_lt
  norm_num at this

/-! ### Rates -/

theorem birthRate_P₀_00 : birthRate P₀ (0, 0) = 1 := by
  simp [birthRate, P₀]

theorem birthRate_P₀_01 : birthRate P₀ (0, 1) = 1 / 2 := by
  norm_num [birthRate, P₀]

theorem birthRate_P₀_10 : birthRate P₀ (1, 0) = 9 / 10 := by
  norm_num [birthRate, P₀]

theorem birthRate_P₀_11 : birthRate P₀ (1, 1) = 3 / 5 := by
  norm_num [birthRate, P₀]

/-- The drug halves the division rate of sensitive cells in compartment `1`, where `D_1 = IC₅₀`. -/
example : birthRate P₀ (0, 1) = birthRate P₀ (0, 0) / 2 := by
  rw [birthRate_P₀_01, birthRate_P₀_00]

/-- Resistant cells divide faster than sensitive cells under the drug... -/
example : birthRate P₀ (0, 1) < birthRate P₀ (1, 1) := by
  rw [birthRate_P₀_01, birthRate_P₀_11]
  norm_num

/-- ... and slower without it (cost of resistance). -/
example : birthRate P₀ (1, 0) < birthRate P₀ (0, 0) := by
  rw [birthRate_P₀_10, birthRate_P₀_00]
  norm_num

example : birthRate P₀ (1, 1) ≠ birthRate P₀ (1, 0) := by
  rw [birthRate_P₀_11, birthRate_P₀_10]
  norm_num

/-- The Hill form of the division rate agrees at `(1, 1)`. -/
example : birthRate P₀ (1, 1) =
    9 / 10 * (1 - MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill 1 2 1) := by
  rw [birthRate_eq_hill hP₀]
  norm_num [P₀]

theorem deathRate_P₀_00 : deathRate P₀ (0, 0) = 1 / 2 := by
  simp [deathRate, P₀]

/-- The death rate depends on the compartment only. -/
example : deathRate P₀ (1, 0) = deathRate P₀ (0, 0) := rfl

example : deathRate P₀ (0, 1) ≠ deathRate P₀ (0, 0) := by
  norm_num [deathRate, P₀]

example : mutationProb P₀ (0, 1) = 1 / 10 := by
  simp [mutationProb, P₀]

example : mutationProb P₀ (1, 0) = 0 := by
  simp [mutationProb]

example : mutationProb P₀ (1, 1) ≠ P₀.u := by
  norm_num [mutationProb, P₀]

example : mutantType (0, 1) = (1, 1) := rfl

example : mutantType (0, 1) ≠ (1, 0) := by decide

example : migrantType (1, 0) = (1, 1) := rfl

example : migrantType (0, 1) = (0, 0) := rfl

example : migrantType (0, 1) ≠ (0, 1) := by decide

/-! ### The backward equations -/

/-- The backward field at `F = (1/2, 1/2, 0, 0)` and type `(0, 0)`:
`1/2 + (9/10)(1/4) + 0 + (1/4)(1/2) - (7/4)(1/2) = -1/40`. -/
theorem backwardField_P₀_half :
    backwardField P₀ (fun k => if k.1 = 0 then 1 / 2 else 0) (0, 0) = -1 / 40 := by
  simp only [backwardField, birthRate_P₀_00, deathRate_P₀_00, mutationProb, mutantType,
    migrantType]
  norm_num [P₀]

example : backwardField P₀ (fun k => if k.1 = 0 then 1 / 2 else 0) (0, 0) ≠ 0 := by
  rw [backwardField_P₀_half]
  norm_num

/-- At `F = 0` the backward field is the death rate. -/
example : backwardField P₀ 0 (0, 1) = 3 / 4 := by
  simp [backwardField, deathRate, P₀]

/-- A death-only model: no division, death rate `1`, no migration, no mutation. -/
noncomputable def Pdeath : Params where
  β := fun _ => 0
  α := fun _ => 1
  D := ![0, 1]
  ic50 := 1
  ρ := 2
  m := 1
  s := 0
  v := 0
  u := 0

/-- In the death-only model `F_k(0; t) = 1 - e^{-t}` solves the backward equations from `x = 0`.
-/
theorem isBackwardSolution_death :
    IsBackwardSolution Pdeath 0 (fun t _ => 1 - Real.exp (-t)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp
  · refine continuousOn_pi.2 fun _ => ?_
    exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
  · intro t _
    refine hasDerivWithinAt_pi.2 fun k => ?_
    have h : backwardField Pdeath (fun _ => 1 - Real.exp (-t)) k = Real.exp (-t) := by
      simp [backwardField, birthRate, deathRate, mutationProb, Pdeath]
    rw [h]
    have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1
    simpa using hd.hasDerivWithinAt

/-- By uniqueness, every solution of the death-only model from `0` is `1 - e^{-t}`. -/
example {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution Pdeath 0 F) :
    F 1 (1, 0) = 1 - Real.exp (-1) := by
  rw [hF.eqOn isBackwardSolution_death (show (0 : ℝ) ≤ 1 by norm_num)]

/-- The zero curve does not solve the backward equations of `P₀` from `0`: the death rate makes
the right derivative at `t = 0` nonzero. -/
example : ¬ IsBackwardSolution P₀ 0 (fun _ => 0) := by
  intro h
  have h1 := h.2.2 0 le_rfl
  have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : CellType → ℝ)) 0 (Ici 0) 0 :=
    hasDerivWithinAt_const _ _ _
  have h3 := congrFun ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2) (0, 0)
  norm_num [backwardField, deathRate, P₀] at h3

/-- The constant curve `1` does not solve the backward equations from `0`. -/
example : ¬ IsBackwardSolution P₀ 0 (fun _ => 1) := fun h => by
  have := congrFun h.1 (0, 0)
  norm_num at this

/-! ### The population process -/

/-- One sensitive cell in the sanctuary. -/
def one00 : CellType → ℕ := Pi.single (0, 0) 1

example : eventRate P₀ ((0, 0), 0) one00 = 1 / 2 := by
  simp [eventRate, one00, deathRate, P₀]

example : eventRate P₀ ((0, 0), 2) one00 = 1 / 10 := by
  simp [eventRate, one00, mutationProb, birthRate_P₀_00]
  norm_num [P₀]

/-- No resistant cell, so no resistant event. -/
example : eventRate P₀ ((1, 0), 1) one00 = 0 := by
  simp [eventRate, one00]

example : eventRate P₀ ((0, 0), 1) one00 ≠ eventRate P₀ ((0, 0), 2) one00 := by
  simp [eventRate, one00, mutationProb, birthRate_P₀_00]
  norm_num [P₀]

example : successor ((0, 0), 0) one00 = 0 := by decide +kernel

example : successor ((0, 0), 1) one00 = Pi.single (0, 0) 2 := by decide +kernel

example : successor ((0, 0), 2) one00 = one00 + Pi.single (1, 0) 1 := by decide +kernel

example : successor ((0, 0), 3) one00 = Pi.single (0, 1) 1 := by decide +kernel

example : successor ((0, 0), 1) one00 ≠ one00 + Pi.single (1, 0) 1 := by decide +kernel

/-- The total event rate from one sensitive sanctuary cell: `d₀₀ + b₀₀ + v = 7/4`. -/
theorem totalRate_one00 : EventJumpHold.totalRate (eventRate P₀) one00 = 7 / 4 := by
  simp only [EventJumpHold.totalRate, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [eventRate, one00, deathRate, mutationProb, birthRate_P₀_00]
  norm_num [P₀]

/-- Only the death of the sanctuary cell leads to the empty population. -/
theorem filter_death :
    Finset.univ.filter (fun e : CellType × Fin 4 => successor e one00 = 0) = {((0, 0), 0)} := by
  decide +kernel

/-- The first step from one sensitive sanctuary cell is its death with probability
`(1/2) / (7/4) = 2/7`. -/
theorem jumpPMF_one00_zero :
    EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀) one00 0 =
      ENNReal.ofReal (2 / 7) := by
  rw [EventJumpHold.jumpPMF_apply_of_totalRate_ne_zero _ _ _ _ (by rw [totalRate_one00]; norm_num),
    filter_death, Finset.sum_singleton, totalRate_one00]
  congr 1
  simp [eventRate, one00, deathRate, P₀]
  norm_num

/-- Under `stepLaw`, the first jump map sends one sensitive sanctuary cell to the empty
population with probability `2/7`. -/
theorem stepLaw_death :
    stepLaw P₀ hP₀ {ω | (ω 0).1 one00 = 0} = ENNReal.ofReal (2 / 7) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h1 := measurePreserving_eval_infinitePi (fun _ : ℕ => JumpHold.stepMeasure
    (EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀))) 0
  have hs : MeasurableSet {z : ((CellType → ℕ) → CellType → ℕ) × ℝ | z.1 one00 = 0} :=
    ((measurable_pi_apply one00).comp measurable_fst) (measurableSet_singleton 0)
  have h2 := measurePreserving_eval_infinitePi (fun n : CellType → ℕ =>
    (EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀) n).toMeasure) one00
  have hset : {z : ((CellType → ℕ) → CellType → ℕ) × ℝ | z.1 one00 = 0} =
      (Function.eval one00 ⁻¹' {0}) ×ˢ univ := by
    ext z
    simp
  unfold stepLaw JumpHold.inputMeasure
  rw [show {ω : ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ | (ω 0).1 one00 = 0} =
      Function.eval 0 ⁻¹' {z | z.1 one00 = 0} from rfl,
    h1.measure_preimage hs.nullMeasurableSet]
  unfold JumpHold.stepMeasure
  rw [hset, Measure.prod_prod, measure_univ, mul_one,
    h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), jumpPMF_one00_zero]

example : stepLaw P₀ hP₀ {ω | (ω 0).1 one00 = 0} ≠ ENNReal.ofReal (1 / 2) := by
  rw [stepLaw_death, Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
  norm_num

/-- Steps whose jump maps empty every population and whose clocks are `1`. -/
def deathSteps : ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ := fun _ => (fun _ => 0, 1)

theorem jumpTime_deathSteps_one :
    JumpHold.jumpTime (EventJumpHold.holdRate (eventRate P₀)) one00 deathSteps 1 = 4 / 7 := by
  have h1 : EventJumpHold.holdRate (eventRate P₀) one00 = 7 / 4 := by
    rw [EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _
      (by rw [totalRate_one00]; norm_num), totalRate_one00]
  norm_num [JumpHold.jumpTime, JumpHold.holdingTime, ProbabilityTheory.ctmcJumpChain, deathSteps,
    h1]

theorem jumpTime_deathSteps_two :
    JumpHold.jumpTime (EventJumpHold.holdRate (eventRate P₀)) one00 deathSteps 2 = 4 / 7 + 1 := by
  have h0 : EventJumpHold.holdRate (eventRate P₀) 0 = 1 :=
    EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ (by simp [EventJumpHold.totalRate,
      eventRate])
  have h1 : EventJumpHold.holdRate (eventRate P₀) one00 = 7 / 4 := by
    rw [EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _
      (by rw [totalRate_one00]; norm_num), totalRate_one00]
  norm_num [JumpHold.jumpTime, Finset.sum_range_succ, JumpHold.holdingTime,
    ProbabilityTheory.ctmcJumpChain, deathSteps, h0, h1]

/-- With these steps the population is still one sanctuary cell at time `1/2 < 4/7`... -/
example : population P₀ one00 deathSteps (1 / 2) = one00 := by
  have hq : ∀ n, 0 < EventJumpHold.holdRate (eventRate P₀) n :=
    EventJumpHold.holdRate_pos _ (eventRate_nonneg hP₀)
  unfold population
  rw [JumpHold.path_eq_ctmcJumpChain hq (fun _ => zero_le_one) (k := 0)
    (by simp [JumpHold.jumpTime]) (by rw [jumpTime_deathSteps_one]; norm_num)]
  rfl

/-- ... and empty at time `3/4`, since the holding rate of one cell is `7/4`. -/
theorem population_deathSteps : population P₀ one00 deathSteps (3 / 4) = 0 := by
  have hq : ∀ n, 0 < EventJumpHold.holdRate (eventRate P₀) n :=
    EventJumpHold.holdRate_pos _ (eventRate_nonneg hP₀)
  unfold population
  rw [JumpHold.path_eq_ctmcJumpChain hq (fun _ => zero_le_one) (k := 1)
    (by rw [jumpTime_deathSteps_one]; norm_num) (by rw [jumpTime_deathSteps_two]; norm_num)]
  rfl

example : population P₀ one00 deathSteps (3 / 4) ≠ one00 := by
  rw [population_deathSteps]
  decide +kernel

/-- Before time `0` the population is its initial value. -/
example (ω : ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ) :
    population P₀ one00 ω (-1) = one00 := by
  have h : ∃ n, (-1 : ℝ) < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate P₀)) one00 ω n :=
    ⟨0, by simp [JumpHold.jumpTime]⟩
  unfold population JumpHold.path
  split_ifs
  rw [(Nat.find_eq_zero h).2 (by simp [JumpHold.jumpTime])]
  rfl

/-! ### Generating functions -/

example : populationGF P₀ hP₀ (fun _ => 1 / 2) (Pi.single (0, 0) 2) 0 = 1 / 4 := by
  rw [populationGF_zero hP₀]
  simp [Pi.single_apply]
  norm_num

example : populationGF P₀ hP₀ (fun _ => 1 / 2) (Pi.single (0, 0) 2) 0 ≠ 1 / 2 := by
  rw [populationGF_zero hP₀]
  simp [Pi.single_apply]
  norm_num

example : populationGF P₀ hP₀ 1 one00 5 = 1 := populationGF_one hP₀ one00 5

example : generatingFunction P₀ hP₀ noResistanceInput (0, 1) 0 = 1 := by
  rw [generatingFunction_zero hP₀]
  simp [noResistanceInput]

example : generatingFunction P₀ hP₀ noResistanceInput (1, 0) 0 = 0 := by
  rw [generatingFunction_zero hP₀]
  simp [noResistanceInput]

example : generatingFunction P₀ hP₀ noResistanceInput (1, 0) 0 ≠ 1 := by
  rw [generatingFunction_zero hP₀]
  simp [noResistanceInput]

/-! ### Time to resistance -/

example : noResistanceInput (0, 1) = 1 := by simp [noResistanceInput]

example : noResistanceInput (1, 1) = 0 := by simp [noResistanceInput]

example : noResistanceInput ∈ Icc 0 1 := by
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> simp only [noResistanceInput] <;> split_ifs <;> norm_num

/-- A test curve with limit `1/2`. -/
noncomputable def G₀ (t : ℝ) : ℝ := 1 / 2 + Real.exp (-t) / 2

theorem limUnder_G₀ : limUnder atTop G₀ = 1 / 2 := by
  have h : Tendsto G₀ atTop (𝓝 (1 / 2 + 0 / 2)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2)
  simpa using h.limUnder_eq

theorem conditionalNoResistance_G₀ (t : ℝ) : conditionalNoResistance G₀ t = Real.exp (-t) := by
  rw [conditionalNoResistance, limUnder_G₀, G₀]
  ring

example : conditionalNoResistance G₀ 0 = 1 := by
  rw [conditionalNoResistance_G₀, neg_zero, Real.exp_zero]

example : conditionalNoResistance G₀ 1 ≠ 1 := by
  rw [conditionalNoResistance_G₀]
  have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
  exact this.ne

/-- With `G(∞) = 1`, `p_s` is the junk value `0`. -/
example : conditionalNoResistance (fun _ => 1) 0 = 0 := by
  have h : limUnder atTop (fun _ : ℝ => (1 : ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
  simp [conditionalNoResistance, h]

theorem meanTimeToResistance_G₀ : meanTimeToResistance G₀ = 1 := by
  unfold meanTimeToResistance
  simp_rw [conditionalNoResistance_G₀]
  exact integral_exp_neg_Ioi_zero

example : meanTimeToResistance G₀ ≠ 2 := by
  rw [meanTimeToResistance_G₀]
  norm_num

/-- With `p_s ≡ 0` the mean time to resistance is `0`. -/
example : meanTimeToResistance (fun _ => 1) = 0 := by
  have h : limUnder atTop (fun _ : ℝ => (1 : ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
  simp [meanTimeToResistance, conditionalNoResistance, h]

end DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranching
