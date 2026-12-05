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

/-! ### A value of the generating function that depends on the law -/

/-- One sensitive and one resistant cell in the sanctuary. -/
def oneEach : CellType → ℕ := one00 + Pi.single (1, 0) 1

/-- The total event rate of one sensitive and one resistant sanctuary cell:
`(d₀₀ + b₀₀ + v) + (d₁₀ + b₁₀ + v) = 7/4 + 33/20 = 17/5`. -/
theorem totalRate_oneEach : EventJumpHold.totalRate (eventRate P₀) oneEach = 17 / 5 := by
  simp only [EventJumpHold.totalRate, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [eventRate, oneEach, one00, deathRate, mutationProb, birthRate_P₀_00, birthRate_P₀_10]
  norm_num [P₀]

/-- The first step from one sensitive sanctuary cell is a division with a resistant daughter
with positive probability. -/
theorem jumpPMF_one00_oneEach_ne_zero :
    EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀) one00 oneEach ≠ 0 := by
  rw [EventJumpHold.jumpPMF_apply_of_totalRate_ne_zero _ _ _ _ (by rw [totalRate_one00]; norm_num),
    totalRate_one00, Ne, ENNReal.ofReal_eq_zero, not_le]
  have hmem : ((0, 0), 2) ∈
      Finset.univ.filter (fun e : CellType × Fin 4 => successor e one00 = oneEach) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by decide +kernel⟩
  have hrate : eventRate P₀ ((0, 0), 2) one00 = 1 / 10 := by
    simp [eventRate, one00, mutationProb, birthRate_P₀_00]
    norm_num [P₀]
  have hpos : 0 < ∑ e ∈ Finset.univ.filter
      (fun e : CellType × Fin 4 => successor e one00 = oneEach), eventRate P₀ e one00 :=
    lt_of_lt_of_le (by rw [hrate]; norm_num)
      (Finset.single_le_sum (fun e _ => eventRate_nonneg hP₀ e one00) hmem)
  positivity

/-- An exponential clock of rate `1` falls in `(a, b]` with positive probability when
`0 ≤ a < b`. -/
theorem expMeasure_Ioc_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ProbabilityTheory.expMeasure 1 (Ioc a b) ≠ 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hb : 0 ≤ b := ha.trans hab.le
  rw [← ProbabilityTheory.measure_cdf (ProbabilityTheory.expMeasure 1),
    StieltjesFunction.measure_Ioc]
  simp only [ProbabilityTheory.cdf_expMeasure_eq one_pos, ha, hb, ↓reduceIte, one_mul]
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  have := Real.exp_lt_exp.2 (show -b < -a by linarith)
  linarith

/-- Step sequences of the jump-hold construction for the drug-sanctuary model. -/
abbrev Steps := ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ

/-- First steps that are a division with a resistant daughter, with clock in `(0, 1]`. -/
def mutantStep : Set (((CellType → ℕ) → CellType → ℕ) × ℝ) :=
  {z | z.1 one00 = oneEach ∧ z.2 ∈ Ioc 0 1}

/-- Second steps with clock in `(17/5, 5]`. -/
def lateStep : Set (((CellType → ℕ) → CellType → ℕ) × ℝ) := {z | z.2 ∈ Ioc (17 / 5) 5}

theorem measurableSet_mutantStep : MeasurableSet mutantStep := by
  have ha : MeasurableSet {z : ((CellType → ℕ) → CellType → ℕ) × ℝ | z.1 one00 = oneEach} :=
    (measurableSet_singleton oneEach).preimage ((measurable_pi_apply one00).comp measurable_fst)
  exact ha.inter (measurable_snd measurableSet_Ioc)

theorem measurableSet_lateStep : MeasurableSet lateStep := measurable_snd measurableSet_Ioc

/-- The step sequences whose first step is `mutantStep` and whose second step is `lateStep`. -/
def mutantFirstSteps : Set Steps :=
  Set.pi (↑({0, 1} : Finset ℕ)) fun i => if i = 0 then mutantStep else lateStep

theorem measurableSet_mutantFirstSteps : MeasurableSet mutantFirstSteps := by
  refine MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ?_
  split_ifs
  · exact measurableSet_mutantStep
  · exact measurableSet_lateStep

theorem stepLaw_mutantFirstSteps_ne_zero : stepLaw P₀ hP₀ mutantFirstSteps ≠ 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h2 := measurePreserving_eval_infinitePi (fun n : CellType → ℕ =>
    (EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀) n).toMeasure) one00
  have key := Measure.infinitePi_pi (μ := fun _ : ℕ => JumpHold.stepMeasure
      (EventJumpHold.jumpPMF (eventRate P₀) successor (eventRate_nonneg hP₀)))
    (s := ({0, 1} : Finset ℕ)) (t := fun i => if i = 0 then mutantStep else lateStep)
    (fun i _ => by
      split_ifs
      · exact measurableSet_mutantStep
      · exact measurableSet_lateStep)
  have e0 : mutantStep = ((Function.eval one00 : ((CellType → ℕ) → CellType → ℕ) → CellType → ℕ)
      ⁻¹' {oneEach}) ×ˢ Ioc 0 1 := by
    ext z
    simp [mutantStep]
  have e1 : lateStep = univ ×ˢ Ioc (17 / 5) 5 := by
    ext z
    simp [lateStep]
  unfold stepLaw JumpHold.inputMeasure mutantFirstSteps
  rw [key, Finset.prod_pair (by norm_num)]
  simp only [↓reduceIte, one_ne_zero]
  unfold JumpHold.stepMeasure
  rw [e0, e1, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact mul_ne_zero (mul_ne_zero jumpPMF_one00_oneEach_ne_zero
    (expMeasure_Ioc_ne_zero le_rfl one_pos)) (expMeasure_Ioc_ne_zero (by norm_num) (by norm_num))

/-- On these steps the population at time `1` is one sensitive and one resistant cell. -/
theorem population_of_mem_mutantFirstSteps {ω : Steps} (hω : ω ∈ mutantFirstSteps) :
    population P₀ one00 ω 1 = oneEach := by
  have h0 := hω 0 (by simp)
  have h1 := hω 1 (by simp)
  simp only [↓reduceIte, one_ne_zero, mutantStep, lateStep, Set.mem_ofPred_eq, mem_Ioc] at h0 h1
  obtain ⟨hξ, hc0, hc0'⟩ := h0
  obtain ⟨hc1, -⟩ := h1
  have hq1 : EventJumpHold.holdRate (eventRate P₀) one00 = 7 / 4 := by
    rw [EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _
      (by rw [totalRate_one00]; norm_num), totalRate_one00]
  have hq2 : EventJumpHold.holdRate (eventRate P₀) oneEach = 17 / 5 := by
    rw [EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _
      (by rw [totalRate_oneEach]; norm_num), totalRate_oneEach]
  have hc1' : 1 < (ω 1).2 / (17 / 5) := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hc0'' : 0 ≤ (ω 0).2 / (7 / 4) := div_nonneg hc0.le (by norm_num)
  have hT : (1 : ℝ) < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate P₀)) one00 ω 2 := by
    simp only [JumpHold.jumpTime, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      JumpHold.holdingTime, ProbabilityTheory.ctmcJumpChain, hξ, hq1, hq2, zero_add]
    linarith
  unfold population
  rw [← JumpHold.stateAt_eq_path zero_le_one hT]
  have hs0 : ¬ (1 : ℝ) < (ω 0).2 / EventJumpHold.holdRate (eventRate P₀) one00 := by
    rw [hq1, not_lt, div_le_iff₀ (by norm_num)]
    linarith
  have hs1 : 1 - (ω 0).2 / EventJumpHold.holdRate (eventRate P₀) one00 <
      (ProbabilityTheory.ctmcShift 1 ω 0).2 / EventJumpHold.holdRate (eventRate P₀) oneEach := by
    simp only [ProbabilityTheory.ctmcShift, add_zero, hq1, hq2]
    linarith
  simp only [JumpHold.stateAt, hs0, ↓reduceIte, hξ, hs1]

theorem prod_noResistanceInput_le_one (n : CellType → ℕ) :
    ∏ k, noResistanceInput k ^ n k ≤ 1 := by
  have h0 : ∀ k, 0 ≤ noResistanceInput k := fun k => by
    simp only [noResistanceInput]
    split_ifs <;> norm_num
  have h1 : ∀ k, noResistanceInput k ≤ 1 := fun k => by
    simp only [noResistanceInput]
    split_ifs <;> norm_num
  exact Finset.prod_le_one₀ (fun k _ => pow_nonneg (h0 k) _) (fun k _ => pow_le_one₀ (h0 k) (h1 k))

/-- The generating function of one sensitive sanctuary cell at `X = (1, 1, 0, 0)` and time `1`
is below `1`: with positive probability a resistant cell is present at time `1`. -/
theorem populationGF_noResistance_lt_one :
    populationGF P₀ hP₀ noResistanceInput one00 1 < 1 := by
  have hP : IsProbabilityMeasure (stepLaw P₀ hP₀) := by
    unfold stepLaw
    infer_instance
  have hA := measurableSet_mutantFirstSteps
  have hA0 := stepLaw_mutantFirstSteps_ne_zero
  have hle : ∀ ω, ∏ k, noResistanceInput k ^ population P₀ one00 ω 1 k ≤
      1 - mutantFirstSteps.indicator (1 : Steps → ℝ) ω := by
    intro ω
    by_cases hω : ω ∈ mutantFirstSteps
    · rw [Set.indicator_of_mem hω, population_of_mem_mutantFirstSteps hω]
      have : ∏ k, noResistanceInput k ^ oneEach k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (1, 0)) (by simp [noResistanceInput, oneEach, one00])
      rw [this, Pi.one_apply]
      norm_num
    · rw [Set.indicator_of_notMem hω, sub_zero]
      exact prod_noResistanceInput_le_one _
  unfold populationGF
  by_cases hint : Integrable (fun ω => ∏ k, noResistanceInput k ^ population P₀ one00 ω 1 k)
    (stepLaw P₀ hP₀)
  · have hind : Integrable (mutantFirstSteps.indicator (1 : Steps → ℝ)) (stepLaw P₀ hP₀) :=
      (integrable_const (1 : ℝ)).indicator hA
    calc ∫ ω, ∏ k, noResistanceInput k ^ population P₀ one00 ω 1 k ∂stepLaw P₀ hP₀
        ≤ ∫ ω, (1 - mutantFirstSteps.indicator (1 : Steps → ℝ) ω) ∂stepLaw P₀ hP₀ :=
          integral_mono hint ((integrable_const 1).sub hind) hle
      _ = 1 - (stepLaw P₀ hP₀).real mutantFirstSteps := by
          rw [integral_sub (integrable_const 1) hind, integral_const, probReal_univ, one_smul,
            integral_indicator_one hA]
      _ < 1 := by
          have : 0 < (stepLaw P₀ hP₀).real mutantFirstSteps :=
            ENNReal.toReal_pos hA0 (measure_ne_top _ _)
          linarith
  · rw [integral_undef hint]
    norm_num

/-- The value at time `1` differs from the value `1` at time `0`. -/
example : populationGF P₀ hP₀ noResistanceInput one00 1 ≠
    populationGF P₀ hP₀ noResistanceInput one00 0 := by
  rw [populationGF_zero hP₀]
  have h : ∏ k, noResistanceInput k ^ one00 k = 1 := by
    simp [noResistanceInput, one00, Pi.single_apply]
  rw [h]
  exact populationGF_noResistance_lt_one.ne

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
