/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteKernelLearner
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-! Regression tests for finite-horizon stopping, exact labels and the joint output tag. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace MathlibExt.Probability.FiniteKernelLearner

private noncomputable def scripted (s : UnitSphere 1) (start : Action 1)
    (next : Fin 2 → State 1 → Observation 1 → Action 1) : FiniteKernelLearner 1 1 2 where
  initial := PMF.pure start
  transition i q obs := PMF.pure (next i q obs)
  output _ := Measure.dirac s
  output_probability _ := by infer_instance

-- Neither row can change an initial stop, even though either would select a different state.
private noncomputable def stopAtStart (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 :=
  scripted s (true, 1) (fun _ _ _ ↦ (true, 0))

private theorem stopAtStart_run (s : UnitSphere 1) (obs : Fin 2 → Observation 1) :
    (stopAtStart s).run obs 2 = PMF.pure (.inr (0, 1)) := by
  let K := stopAtStart s
  have h0 : K.run obs 0 = PMF.pure (.inr (0, 1)) := by
    simp only [run_zero, K, stopAtStart, scripted, PMF.pure_bind, destination_stop]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), K.run_succ obs 0 (by decide), h0]
  simp only [PMF.pure_bind, step_stopped]

-- The first observation stops at state 1. A second transition would stop at state 0 instead.
private noncomputable def stopAfterFirst (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 :=
  scripted s (false, 0) (fun i _ _ ↦ if i = 0 then (true, 1) else (true, 0))

example (s : UnitSphere 1) (obs : Fin 2 → Observation 1) :
    (stopAfterFirst s).run obs 2 = PMF.pure (.inr (1, 1)) := by
  let K := stopAfterFirst s
  have h0 : K.run obs 0 = PMF.pure (.inl 0) := by
    simp only [run_zero, K, stopAfterFirst, scripted, PMF.pure_bind, destination_continue]
  have h1 : K.run obs 1 = PMF.pure (.inr (1, 1)) := by
    rw [K.run_succ obs 0 (by decide), h0, PMF.pure_bind, step_active]
    change (K.transition 0 0 (obs 0)).bind _ = _
    simp [K, stopAfterFirst, scripted]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), h1]
  simp only [PMF.pure_bind, step_stopped]

private noncomputable def clockRows (s : UnitSphere 1) : Rows 1 2 :=
  fun i ↦ if i = 0 then 0 else s.val

-- Only the intended labelled row at each index, with the correct previous state, continues.
private noncomputable def chronological (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 := by
  classical
  exact scripted s (false, 0) fun i q obs ↦
    if i = 0 then
      if q = 0 ∧ obs = (0, 0) then (false, 1) else (true, 0)
    else if q = 1 ∧ obs = (s.val, 1) then (false, 1) else (true, 0)

private theorem chronological_run (s : UnitSphere 1) :
    (chronological s).run (labelledRows s (clockRows s)) 2 = PMF.pure (.inl 1) := by
  let K := chronological s
  let obs := labelledRows s (clockRows s)
  have hi : (1 : Fin 2) ≠ 0 := by decide
  have hObs0 : obs 0 = (0, 0) := by simp [obs, clockRows]
  have hObs1 : obs 1 = (s.val, 1) := by
    have hn : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
    simp [obs, clockRows, hi, hn]
  have hNext0 : K.transition 0 0 (obs 0) = PMF.pure (false, 1) := by
    rw [hObs0]
    simp [K, chronological, scripted]
  have hNext1 : K.transition 1 1 (obs 1) = PMF.pure (false, 1) := by
    rw [hObs1]
    simp [K, chronological, scripted, hi]
  have h0 : K.run obs 0 = PMF.pure (.inl 0) := by
    simp only [run_zero, K, chronological, scripted, PMF.pure_bind, destination_continue]
  have h1 : K.run obs 1 = PMF.pure (.inl 1) := by
    rw [K.run_succ obs 0 (by decide), h0, PMF.pure_bind, step_active]
    change (K.transition 0 0 (obs 0)).bind _ = _
    simp only [hNext0, PMF.pure_bind, destination_continue]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), h1, PMF.pure_bind, step_active]
  change (K.transition 1 1 (obs 1)).bind _ = _
  simp only [hNext1, PMF.pure_bind, destination_continue]

private theorem horizonTag : terminalTag (.inl 1 : RunState 1 2) = (2, 1) :=
  terminalTag_active 1

-- At the horizon the still-active state is retained in the tag, and the output is the signal.
example (s : UnitSphere 1) :
    (chronological s).conditionalSuccess (angularError s s) s (clockRows s) {(2, 1)} = 1 := by
  rw [conditionalSuccess_eq, jointLaw_apply_of_run_eq_pure _ _ (chronological_run s)
    (measurableSet_successEvent _ _ _), horizonTag]
  change Measure.dirac s _ = 1
  apply Measure.dirac_apply_of_mem
  simp

-- The same run has no success mass at the earlier time, even allowing every state there.
example (s : UnitSphere 1) :
    (chronological s).conditionalSuccess (angularError s s) s (clockRows s) {p | p.1 = 1} = 0 := by
  rw [conditionalSuccess_eq, jointLaw_apply_of_run_eq_pure _ _ (chronological_run s)
    (measurableSet_successEvent _ _ _), horizonTag]
  suffices h : (fun y : UnitSphere 1 ↦ (((2, 1) : Tag 1 2), y)) ⁻¹'
      successEvent (angularError s s) s {p | p.1 = 1} = ∅ by rw [h, measure_empty]
  apply Set.ext
  intro y
  simp [show (2 : Fin 3) ≠ 1 by decide]

private noncomputable def splitWeight (b : Bool) : ℝ≥0 := if b then 1 / 4 else 3 / 4

private noncomputable def splitCoin : PMF Bool :=
  PMF.ofFintype (fun b ↦ (splitWeight b : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add, ← ENNReal.coe_one]
    congr 1
    norm_num [splitWeight])

private def splitState (b : Bool) : State 1 := if b then 0 else 1

private noncomputable def opposite (s : UnitSphere 1) : UnitSphere 1 :=
  ⟨-s.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.mp s.property)⟩

private theorem alignedError (s : UnitSphere 1) : angularError s s = 0 := by
  rw [angularError_eq, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp s.property, one_pow, Real.arccos_one]

private theorem oppositeError (s : UnitSphere 1) : angularError s (opposite s) = Real.pi := by
  rw [angularError_eq]
  change Real.arccos ⟪s.val, -s.val⟫ = Real.pi
  rw [inner_neg_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp s.property, one_pow, Real.arccos_neg_one]

private noncomputable def splitLearner (s : UnitSphere 1) : FiniteKernelLearner 1 1 0 where
  initial := splitCoin.map (fun b ↦ (true, splitState b))
  transition i := Fin.elim0 i
  output p := Measure.dirac (if p.2 = 0 then s else opposite s)
  output_probability _ := by infer_instance

private theorem split_run (s : UnitSphere 1) (obs : Fin 0 → Observation 1) :
    (splitLearner s).run obs 0 = splitCoin.map (fun b ↦ .inr (0, splitState b)) := by
  rw [run_zero]
  change (splitCoin.map (fun b ↦ (true, splitState b))).bind _ = _
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  simp only [Function.comp_def, destination_stop]

open scoped Classical in
private theorem split_joint (s : UnitSphere 1) (obs : Fin 0 → Observation 1)
    {B : Set (Result 1 1 0)} (hB : MeasurableSet B) :
    (splitLearner s).jointLaw obs B =
      (splitWeight true : ℝ≥0∞) * (if ((0, 0), s) ∈ B then 1 else 0) +
      (splitWeight false : ℝ≥0∞) * (if ((0, 1), opposite s) ∈ B then 1 else 0) := by
  classical
  rw [jointLaw_apply _ _ hB, split_run]
  have hd (p : Tag 1 0) (y : UnitSphere 1) :
      Measure.dirac y ((fun z ↦ (p, z)) ⁻¹' B) = if (p, y) ∈ B then 1 else 0 := by
    have h : Measurable (fun z : UnitSphere 1 ↦ (p, z)) := by fun_prop
    rw [Measure.dirac_apply' _ (h hB)]
    simp [Set.indicator]
  let tagOf (b : Bool) : RunState 1 0 := .inr (0, splitState b)
  let mass (q : RunState 1 0) :=
    (splitLearner s).output (terminalTag q) ((fun z ↦ (terminalTag q, z)) ⁻¹' B)
  change (∑ q, (splitCoin.map tagOf) q * mass q) = _
  simp only [PMF.map_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have h (b : Bool) :
      (∑ q, (@ite ℝ≥0∞ (q = tagOf b) (Classical.propDecidable _) (splitCoin b) 0) * mass q) =
        splitCoin b * mass (tagOf b) := by
    rw [Finset.sum_eq_single (tagOf b)]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      rw [ite_eq_right hq, zero_mul]
    · simp
  calc
    _ = splitCoin true * mass (tagOf true) + splitCoin false * mass (tagOf false) :=
      congrArg₂ (· + ·) (h true) (h false)
    _ = _ := by simp [mass, tagOf, splitState, splitLearner, splitCoin, hd]

-- Unequal weights and distinct output directions allow us to test the tag and angle separately.
example (s : UnitSphere 1) (rows : Rows 1 0) :
    (splitLearner s).jointLaw (labelledRows s rows) (Prod.fst ⁻¹' {(0, 0)}) =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    (splitLearner s).jointLaw (labelledRows s rows) (Prod.fst ⁻¹' {(0, 1)}) =
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  constructor
  · rw [split_joint _ _ (measurableSet_singleton (0, 0) |>.preimage measurable_fst)]
    simp [splitWeight]
  · rw [split_joint _ _ (measurableSet_singleton (0, 1) |>.preimage measurable_fst)]
    simp [splitWeight]

example (s : UnitSphere 1) (rows : Rows 1 0) :
    (splitLearner s).conditionalSuccess 0 s rows {(0, 0)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    (splitLearner s).conditionalSuccess 0 s rows {(0, 1)} = 0 ∧
    (splitLearner s).conditionalSuccess Real.pi s rows {(0, 1)} =
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp only [conditionalSuccess_eq]
  rw [split_joint _ _ (measurableSet_successEvent _ _ _),
    split_joint _ _ (measurableSet_successEvent _ _ _),
    split_joint _ _ (measurableSet_successEvent _ _ _)]
  simp [alignedError, oppositeError, splitWeight, Real.pi_pos.not_ge]

private noncomputable def transitionSplit (s : UnitSphere 1) : FiniteKernelLearner 1 1 1 where
  initial := PMF.pure (false, 0)
  transition _ _ _ := splitCoin.map (fun b ↦ (b, splitState b))
  output _ := Measure.dirac s
  output_probability _ := by infer_instance

private def splitDestination (b : Bool) : RunState 1 1 := destination 1 (b, splitState b)

private theorem transitionSplit_run (s : UnitSphere 1) (obs : Fin 1 → Observation 1) :
    (transitionSplit s).run obs 1 = splitCoin.map splitDestination := by
  rw [run_succ _ _ 0 (by decide : 0 < 1), run_zero]
  simp [transitionSplit, step_active, ← PMF.bind_pure_comp,
    Function.comp_def, splitDestination]

-- Unlike the initial-mixture test, this run starts active and consumes a row.
example (s : UnitSphere 1) (rows : Rows 1 1) :
    (transitionSplit s).run (labelledRows s rows) 1 (.inr (1, 0)) =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    (transitionSplit s).run (labelledRows s rows) 1 (.inl 1) =
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [transitionSplit_run]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [splitCoin, splitWeight, splitDestination, splitState]

open scoped Classical in
private theorem transitionSplit_tagMass (s : UnitSphere 1) (obs : Fin 1 → Observation 1)
    (p : Tag 1 1) :
    (transitionSplit s).jointLaw obs (Prod.fst ⁻¹' {p}) =
      (if ((1, 0) : Tag 1 1) = p then (splitWeight true : ℝ≥0∞) else 0) +
      (if ((1, 1) : Tag 1 1) = p then (splitWeight false : ℝ≥0∞) else 0) := by
  classical
  rw [jointLaw_apply _ _ ((measurableSet_singleton p).preimage measurable_fst),
    transitionSplit_run]
  let mass (q : RunState 1 1) : ℝ≥0∞ := if terminalTag q = p then 1 else 0
  have h (q : RunState 1 1) :
      (transitionSplit s).output (terminalTag q)
        ((fun y ↦ (terminalTag q, y)) ⁻¹' (Prod.fst ⁻¹' {p})) = mass q := by
    change Measure.dirac s ((fun y ↦ (terminalTag q, y)) ⁻¹' (Prod.fst ⁻¹' {p})) = mass q
    have hm : Measurable (fun y : UnitSphere 1 ↦ (terminalTag q, y)) := by fun_prop
    rw [Measure.dirac_apply' _ (hm ((measurableSet_singleton p).preimage measurable_fst))]
    simp [Set.indicator, mass]
  simp only [h, PMF.map_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have hsum (b : Bool) :
      (∑ q, (@ite ℝ≥0∞ (q = splitDestination b) (Classical.propDecidable _) (splitCoin b) 0) *
        mass q) = splitCoin b * mass (splitDestination b) := by
    rw [Finset.sum_eq_single (splitDestination b)]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      rw [ite_eq_right hq, zero_mul]
    · simp
  rw [hsum true, hsum false]
  simp [splitDestination, splitState, splitCoin, mass, Fin.last]

-- An active terminal branch and a stopped terminal branch both retain their state labels.
example (s : UnitSphere 1) (rows : Rows 1 1) :
    (transitionSplit s).jointLaw (labelledRows s rows) (Prod.fst ⁻¹' {(1, 0)}) =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    (transitionSplit s).jointLaw (labelledRows s rows) (Prod.fst ⁻¹' {(1, 1)}) =
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp [transitionSplit_tagMass, splitWeight]

open scoped Classical in
private theorem stopAtStart_mass (out s : UnitSphere 1) (rows : Rows 1 2)
    (ε : ℝ) (tags : Set (Tag 1 2)) :
    (stopAtStart out).conditionalSuccess ε s rows tags =
      if (((0, 1), out) : Result 1 1 2) ∈ successEvent ε s tags then 1 else 0 := by
  rw [conditionalSuccess_eq, jointLaw_apply_of_run_eq_pure _ _
    (stopAtStart_run out (labelledRows s rows)) (measurableSet_successEvent _ _ _),
    terminalTag_stopped]
  change Measure.dirac out ((fun y ↦ (((0, 1) : Tag 1 2), y)) ⁻¹' successEvent ε s tags) = _
  have hm : Measurable (fun y : UnitSphere 1 ↦ (((0, 1) : Tag 1 2), y)) := by fun_prop
  rw [Measure.dirac_apply' _ (hm (measurableSet_successEvent _ _ _))]
  simp [Set.indicator]

private theorem error_le_pi (s out : UnitSphere 1) : angularError s out ≤ Real.pi := by
  rw [angularError_eq]
  exact Real.arccos_le_pi _

private theorem startUniform (out : UnitSphere 1) (t : Fin 3) :
    (stopAtStart out).uniformFixedSuccess Real.pi t = if 0 = t then 1 else 0 := by
  let : IsProbabilityMeasure (sphereLaw 1) := isProbabilityMeasure_sphereLaw (by decide)
  have h (s : UnitSphere 1) (rows : Rows 1 2) :
      (stopAtStart out).conditionalSuccess Real.pi s rows {p | p.1 = t} =
        if 0 = t then 1 else 0 := by
    rw [stopAtStart_mass]
    simp [error_le_pi]
  simp only [uniformFixedSuccess, uniformSuccess, h, lintegral_const, measure_univ, mul_one]

private noncomputable def seedMass : Measure Unit := (2 : ℝ≥0∞) • Measure.dirac ()

private theorem seedMass_univ : seedMass Set.univ = 2 := by simp [seedMass, smul_apply]

-- Time zero succeeds at tolerance π. The arbitrary seed measure doubles the integral.
example (out : UnitSphere 1) :
    seededFixedSuccess (fun _ : Unit ↦ stopAtStart out) seedMass Real.pi 0 = 2 ∧
    seededFixedSuccess (fun _ : Unit ↦ stopAtStart out) seedMass Real.pi 1 = 0 := by
  have h₀ : (stopAtStart out).uniformFixedSuccess Real.pi 0 = 1 := by simp [startUniform]
  have h₁ : (stopAtStart out).uniformFixedSuccess Real.pi 1 = 0 := by simp [startUniform]
  constructor
  · change (∫⁻ _ : Unit, (stopAtStart out).uniformFixedSuccess Real.pi 0 ∂seedMass) = 2
    simp only [h₀, lintegral_const, one_mul, seedMass_univ]
  · change (∫⁻ _ : Unit, (stopAtStart out).uniformFixedSuccess Real.pi 1 ∂seedMass) = 0
    simp only [h₁, lintegral_zero]

-- With tolerance zero and a fixed signal, the antipode contributes no mass.
example (out : UnitSphere 1) :
    seededPointwiseSuccess (fun _ : Unit ↦ stopAtStart out) seedMass 0 out = 2 ∧
    seededPointwiseSuccess (fun _ : Unit ↦ stopAtStart out) seedMass 0 (opposite out) = 0 := by
  have hOpp : angularError (opposite out) out = Real.pi := by
    rw [← oppositeError out, angularError_eq, angularError_eq, real_inner_comm]
  have hprod :
      (seedMass.prod (SubsphereRegression.FixedStream.rowsLaw (Row 1) 2)) Set.univ = 2 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, seedMass_univ, measure_univ, mul_one]
  have hGood (rows : Rows 1 2) : (stopAtStart out).conditionalSuccess 0 out rows = 1 := by
    rw [stopAtStart_mass]
    simp [alignedError]
  have hBad (rows : Rows 1 2) : (stopAtStart out).conditionalSuccess 0 (opposite out) rows = 0 := by
    rw [stopAtStart_mass]
    simp [hOpp, Real.pi_pos.not_ge]
  constructor
  · simp only [seededPointwiseSuccess, hGood, lintegral_const, one_mul, hprod]
  · simp only [seededPointwiseSuccess, hBad, lintegral_zero]

example (out : UnitSphere 1) : (stopAtStart out).CompletedRules := by
  intro i q a
  change AEMeasurable (fun _ : Observation 1 ↦ PMF.pure ((true, 0) : Action 1) a) _
  exact aemeasurable_const

example (out : UnitSphere 1) :
    JointSuccessMeasurable (fun _ : Unit ↦ stopAtStart out) seedMass Real.pi := by
  have h (s : UnitSphere 1) (rows : Rows 1 2) :
      (stopAtStart out).conditionalSuccess Real.pi s rows = 1 := by
    rw [stopAtStart_mass]
    simp [error_le_pi]
  simp only [JointSuccessMeasurable, h]
  exact aemeasurable_const

end MathlibExt.Probability.FiniteKernelLearner
