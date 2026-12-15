/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SDE.KilledDynkin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set MetaMathlibExt.Probability.SDE
open scoped NNReal

namespace MathlibExtTest.Probability.SDE.KilledDynkin

private noncomputable def shiftedKill {E : Type*} (t : ℝ≥0) (_ : E) : ℝ :=
  if t ≤ 1 then 0 else 2

private lemma shiftedKill_measurable {E : Type*} [MeasurableSpace E] :
    Measurable (Function.uncurry (shiftedKill (E := E))) :=
  measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const

private lemma shiftedKill_nonneg {E : Type*} (t : ℝ≥0) (x : E) : 0 ≤ shiftedKill t x := by
  unfold shiftedKill
  split_ifs <;> norm_num

private lemma shiftedKill_le {E : Type*} (t : ℝ≥0) (x : E) : shiftedKill t x ≤ 2 := by
  unfold shiftedKill
  split_ifs <;> norm_num

-- The discontinuity is in absolute time; starting at two puts the unit age interval after it.
private lemma shifted_survival {E : Type*} [NormedAddCommGroup E] (X : C(ℝ≥0, E)) :
    killingSurvival shiftedKill 2 X 1 = Real.exp (-2) := by
  have h : (∫ r in (0 : ℝ)..1, shiftedKill (2 + r.toNNReal) (X r.toNNReal)) =
      ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r _
    have ht : (1 : ℝ≥0) < 2 + r.toNNReal :=
      (by norm_num : (1 : ℝ≥0) < 2).trans_le (le_add_right le_rfl)
    simp [shiftedKill, not_le_of_gt ht]
  rw [killingSurvival, h]
  norm_num [intervalIntegral.integral_const]

example (X : C(ℝ≥0, ℝ)) : killingSurvival shiftedKill 2 X 1 = Real.exp (-2) :=
  shifted_survival X

private abbrev Point := EuclideanSpace ℝ (Fin 0)

private def zeroDrift (_t : ℝ≥0) (_x : Point) : Point := 0

private lemma zeroMeas : Measurable (Function.uncurry zeroDrift) := measurable_const

private lemma zeroLip (t : ℝ≥0) : LipschitzWith 0 (zeroDrift t) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp [zeroDrift]

private lemma zeroInt (T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => zeroDrift r.toNNReal 0) volume 0 T := intervalIntegrable_const

-- In dimension zero the Brownian hypotheses are vacuous and the test one has compact support.
-- The integrated equation still includes the nonzero, shifted killing term.
example :
    let X := additiveNoiseSolution zeroMeas 0 zeroLip zeroInt 2 0 (0 : C(ℝ≥0, Point))
    Real.exp (-2) = 1 + ∫ r in (0 : ℝ)..1,
      killedGeneratorAlong zeroDrift shiftedKill 0 (fun _ => 1) 2 X r := by
  let P : Measure Point := Measure.dirac 0
  have : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hCompact : CompactSpace Point := ⟨(show (univ : Set Point).Subsingleton from by
    intro x _ y _
    ext i
    exact Fin.elim0 i).isCompact⟩
  let W (_ : Point) : C(ℝ≥0, Point) := 0
  let x (_ : Point) : Point := 0
  let X := additiveNoiseSolution zeroMeas 0 zeroLip zeroInt 2 0 (0 : C(ℝ≥0, Point))
  have hx : Measurable x := measurable_const
  have hW : Measurable W := measurable_const
  have hi : IndepFun x W P := indepFun_const_left 0 W
  have hd := killedDynkin_additiveNoiseSolution P (EuclideanSpace.basisFun (Fin 0) ℝ) x hx W hW hi
    (iIndepFun.of_subsingleton) (fun i => Fin.elim0 i) zeroMeas 0 zeroLip zeroInt
    shiftedKill_measurable shiftedKill_nonneg shiftedKill_le (by norm_num : (0 : ℝ) ≤ 0) 2 1
    (contDiff_const (c := (1 : ℝ))) (HasCompactSupport.of_compactSpace (fun _ : Point => (1 : ℝ)))
  have he : killingSurvival shiftedKill 2 X 1 = 1 + ∫ r in (0 : ℝ)..1,
      killedGeneratorAlong zeroDrift shiftedKill 0 (fun _ => 1) 2 X r := by
    simpa only [P, W, x, X, Real.sqrt_zero, zero_smul, mul_one, integral_dirac, NNReal.coe_one]
      using hd.2
  rw [← shifted_survival X]
  exact he

end MathlibExtTest.Probability.SDE.KilledDynkin
