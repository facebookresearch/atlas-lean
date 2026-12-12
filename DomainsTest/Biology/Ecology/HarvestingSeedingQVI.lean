/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HarvestingSeedingGrid
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regressions for mixed interventions, the gradient bands, and the signed grid stencil. -/

open Set MeasureTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Ecology.SingularHarvesting

open Domains.Biology.Ecology.SingularHarvesting

private noncomputable def fixture : Model 1 where
  drift x := ![x 0, -2 * x 1]
  noise x := x 0 • !![1, -1; 0, 2]
  harvestPrice x := ![1 + (1 + x 1)⁻¹, 1]
  seedCost x := ![3, 1 + (1 + x 0)⁻¹]
  discount := 1
  discount_pos := zero_lt_one
  drift_zero := by ext i; fin_cases i <;> simp
  noise_zero := by simp

private noncomputable def both : Stock 1 := ![1, 1]

private theorem sumTwo {α : Type*} [AddCommMonoid α] (f : Species 1 → α) :
    (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f

private theorem covBoth : covariance fixture both = !![2, -2; -2, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [covariance, fixture, both, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

example : discountedGenerator fixture both 4 ![2, 3] !![1, 2; 2, 0] = -11 := by
  rw [discountedGenerator, covBoth]
  simp only [sumTwo]
  norm_num [fixture, both]

example : transferReward fixture ![1, 0] ![0, 1 / 2] = 5 / 4 := by
  simp only [transferReward, jumpPayoff, sumTwo]
  norm_num [fixture, max_def]

example : ¬ (qviMax fixture both (-2) ![2, 4] ≤ 0) := by
  intro h
  have hc := ((qvi_le_zero_iff fixture both (-2) ![2, 4]).mp h).2 (1 : Species 1)
  norm_num [fixture, both] at hc

example : qviMax fixture both 0 ![2, 5 / 4] = 0 := by
  apply (qvi_zero_of_noIntervention fixture both 0 _ ?_).mpr rfl
  intro i
  fin_cases i <;> norm_num [fixture, both]

example : gradient (affineBarrier fixture 7) both 0 = 2 ∧
    hessian (affineBarrier fixture 7) both 0 1 = 0 := by
  rw [(affineBarrier_derivatives fixture 7).1, (affineBarrier_derivatives fixture 7).2]
  norm_num [fixture]

example : ¬ JumpDominates mixedJumpModel mixedJumpCandidate := mixedJump_gap

example : ¬ ∀ x ∈ orthant 1, jumpEnvelope mixedJumpModel mixedJumpCandidate x ≤
    (mixedJumpCandidate x : EReal) := by
  intro h
  exact mixedJump_gap ((jumpEnvelope_le_iff mixedJumpModel mixedJumpCandidate).mp h)

example : preStock (![1, 0] : Stock 1) (fun _ (_ : Unit) => ![0, 2]) 0 () = ![1, 0] := by
  simp [preStock]

example : truncatedNoise fixture (fun _ (_ : Unit) => both) 0 1 0 1 () = 0 ∧
    truncatedNoise fixture (fun _ (_ : Unit) => ![2, 1]) 0 1 1 1 () = -1 := by
  norm_num [truncatedNoise, fixture, both, Matrix.smul_apply, min_def, max_def]

private noncomputable def initialAtom : StieltjesFunction ℝ where
  toFun s := if s < 0 then 0 else 1
  mono' := by
    intro a b hab
    by_cases h : b < 0
    · simp [h, hab.trans_lt h]
    · by_cases ha : a < 0 <;> norm_num [ha, h]
  right_continuous' := by
    intro s
    by_cases hs : s < 0
    · have hlt : ∀ᶠ t in 𝓝 s, t < 0 := Iio_mem_nhds hs
      have he : (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) =ᶠ[𝓝 s] fun _ => 0 :=
        hlt.mono fun t ht => ite_eq_left ht
      exact (continuousAt_const.congr he.symm).continuousWithinAt
    · apply (continuousWithinAt_congr_of_mem (f := fun _ : ℝ => (1 : ℝ))
        (fun t ht => ite_eq_right (not_lt.mpr ((le_of_not_gt hs).trans ht))) (le_rfl : s ≤ s)).2
      exact continuousWithinAt_const

example : controlJump (fun (_ : Unit) (_ : Species 1) => initialAtom) 0 () 0 = 1 := by
  unfold controlJump
  rw [StieltjesFunction.measure_singleton]
  have hh : Tendsto (fun t : ℝ => (initialAtom t : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hlt : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    have he : (fun t : ℝ => (initialAtom t : ℝ)) =ᶠ[𝓝[<] (0 : ℝ)] fun _ => 0 :=
      hlt.mono fun t ht => by
        change (if t < 0 then (0 : ℝ) else 1) = 0
        exact ite_eq_left ht
    exact tendsto_const_nhds.congr' he.symm
  rw [leftLim_eq_of_tendsto hh]
  norm_num [initialAtom]

private theorem initialAtom_dirac : initialAtom.measure = Measure.dirac (0 : ℝ) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [StieltjesFunction.measure_Ioc, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · simp [initialAtom, mem_Ioc, ha, hb, not_le_of_gt hb]
    · simp [initialAtom, mem_Ioc, ha, hb, le_of_not_gt hb]
  · have hb : ¬ b < 0 := not_lt_of_ge ((le_of_not_gt ha).trans hab.le)
    simp [initialAtom, mem_Ioc, ha, hb]

example : gross (Measure.dirac ()) fixture fixture.harvestPrice ![1, 0]
    (fun _ (_ : Unit) => ![0, 2]) (fun _ _ => initialAtom) = 3 := by
  simp only [gross, initialAtom_dirac, sumTwo]
  have h0 : (0 : ℝ) ∈ Ici 0 := le_rfl
  norm_num [setLIntegral_dirac, h0, preStock, fixture]

private theorem denomBoth : rowDenom fixture (1 / 2) both = 11 / 2 := by
  rw [rowDenom, covBoth]
  simp only [sumTwo]
  norm_num [fixture, both, Finset.univ_fin2, sumTwo]

example : diagonalMass fixture both 0 1 false = 1 ∧ diagonalMass fixture both 0 1 true = 0 := by
  norm_num [diagonalMass, covariance, fixture, both, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, max_def]

private theorem stockEqTwo (x y : Stock 1) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  funext_iff.trans Fin.forall_fin_two

example : stepProbability fixture (1 / 2) both ![3 / 2, 1 / 2] .diffuse = 2 / 11 := by
  have he₀ : (1 / 2 : ℝ) • (Pi.single (0 : Species 1) 1 : Stock 1) = ![1 / 2, 0] := by
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply]
  have he₁ : (1 / 2 : ℝ) • (Pi.single (1 : Species 1) 1 : Stock 1) = ![0, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply]
  have h₀ : Finset.univ.filter ((0 : Species 1) < ·) = {1} := by decide
  have h₁ : Finset.univ.filter ((1 : Species 1) < ·) = ∅ := by decide
  simp only [stepProbability, denomBoth]
  unfold diffusionMass
  simp only [sumTwo, he₀, he₁, h₀, h₁, Finset.sum_singleton, Finset.sum_empty, stockEqTwo]
  norm_num [diagonalMass, covBoth, Pi.add_apply, Pi.sub_apply, both, max_def]
  norm_num [covariance, fixture, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

example : stepTime fixture (1 / 2) (0 : Stock 1) .diffuse = 1 / 4 ∧
    stepProbability fixture (1 / 2) 0 0 .diffuse = 1 := by
  norm_num [stepTime, stepProbability, rowDenom_origin]

example : GridAllowed (![2, 2] : GridPoint 1 2) (.harvest 0) ∧
    ¬ GridAllowed (![2, 2] : GridPoint 1 2) (.harvest 1) := by
  unfold GridAllowed
  decide

example : gridClock fixture (1 / 2) (fun _ => both) (fun n =>
    if n = 0 then .harvest 0 else .diffuse) 2 = 1 / 22 := by
  norm_num [gridClock, Finset.sum_range_succ, stepTime, denomBoth]

end DomainsTest.Biology.Ecology.SingularHarvesting
