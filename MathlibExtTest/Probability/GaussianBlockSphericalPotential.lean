/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianBlockSphericalPotential
import Mathlib.Tactic.NormNum

/-! # Tests of the ambient spherical potential and actual outgoing block law -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.GaussianBlockSphericalPotential.Tests

open MathlibExt.Probability.SubsphereRegression

-- The ambient radial map retains its value at the origin, even in dimension zero.
example : NormedSpace.normalize (0 : Ambient 0) = 0 :=
  NormedSpace.normalize_zero_eq_zero

-- At width one, an atom at distance 1/2 contributes 2 squared, not 2.
example :
    kernelIntegral (Measure.dirac (EuclideanSpace.single (0 : Fin 16) ((2 : ℝ)⁻¹)))
      (0 : Ambient 16) = 4 := by
  rw [kernelIntegral, lintegral_dirac]
  have hn :
      ‖EuclideanSpace.single (0 : Fin 16) ((2 : ℝ)⁻¹) - (0 : Ambient 16)‖ = (2 : ℝ)⁻¹ := by
    rw [sub_zero, PiLp.norm_single]
    simp
  have hc : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [hn, hc, inv_inv]
  norm_num

-- At width zero a unit Dirac law has kernel value one, but log interaction zero.
example (s : Ambient 15) : logInteraction (Measure.dirac s) = 0 := by
  rw [logInteraction, integral_dirac, kernelIntegral_of_lt_sixteen _ _ (by decide), measure_univ]
  simp

-- The old state and rows stay in the input, and the label uses the same signal.
example (s : Ambient 16) (v : Fin 2) (g : Rows (16 / 16) 16) :
    (ruleInput (d := 16) (N := 2) ((s, v), g)).1 = v ∧
      (ruleInput (d := 16) (N := 2) ((s, v), g)).2.1 = g := ⟨rfl, rfl⟩

open scoped RealInnerProductSpace in
example (v : Fin 2) (i : Fin (16 / 16)) :
    (ruleInput (d := 16) (N := 2)
        ((EuclideanSpace.single (0 : Fin 16) (3 : ℝ), v),
          fun _ : Fin (16 / 16) ↦ EuclideanSpace.single (0 : Fin 16) (2 : ℝ))).2.2 i
        = (6 : ℝ) := by
  simp [ruleInput, rowLabels, EuclideanSpace.inner_single_left]
  norm_num

-- At width zero, even a Dirac mass on the diagonal contributes one.
example (s : Ambient 15) : kernelIntegral (Measure.dirac s) s = 1 := by
  rw [kernelIntegral_of_lt_sixteen _ _ (by decide), measure_univ]

-- At positive width the same diagonal atom contributes infinity, not zero.
example (s : Ambient 16) : kernelIntegral (Measure.dirac s) s = ∞ := by
  rw [kernelIntegral, lintegral_dirac]
  simp

-- If the only atom is in state zero, state one receives no mass and has zero posterior.
example (s : Ambient 1) : posterior (Measure.dirac (s, (0 : Fin 2))) (1 : Fin 2) = 0 := by
  apply posterior_eq_zero_of_component_univ_eq_zero
  rw [stateComponent_apply _ _ MeasurableSet.univ,
    Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton _))]
  simp

-- The occupied state uses its own mass rather than the mass of any other state.
example (s : Ambient 1) :
    stateComponent (Measure.dirac (s, (1 : Fin 2))) (1 : Fin 2) Set.univ = 1 := by
  rw [stateComponent_apply _ _ MeasurableSet.univ,
    Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton _))]
  simp

private def retag (d : ℕ) (target : Fin 2) : BlockRule d 2 :=
  ⟨Kernel.deterministic (fun _ : Fin 2 × Observation d ↦ target) measurable_const,
    inferInstance⟩

private theorem transitionWeight_retag (d : ℕ) (target w : Fin 2) (x : BlockSample d 2) :
    transitionWeight (retag d target) w x = if target = w then 1 else 0 := by
  unfold transitionWeight retag
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton _)]
  simp [Set.indicator_apply]

-- A deterministic rule sending everything to state one leaves the signal law alone.
-- This checks the weighted pushforward itself, not just a kernel weight in isolation.
example {d : ℕ} (μ : Measure (Ambient d × Fin 2)) :
    outgoingLaw μ (retag d 1) = μ.map (fun x ↦ (x.1, (1 : Fin 2))) := by
  have hz : transitionWeight (retag d 1) (0 : Fin 2) = 0 := by
    funext x
    rw [transitionWeight_retag, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have ho : transitionWeight (retag d 1) (1 : Fin 2) = 1 := by
    funext x
    rw [transitionWeight_retag, ite_eq_left rfl]
    rfl
  rw [outgoingLaw, Fin.sum_univ_two, hz, ho, withDensity_zero, Measure.map_zero, zero_add,
    withDensity_one]
  let f : Ambient d × Fin 2 → Ambient d × Fin 2 := fun x ↦ (x.1, 1)
  change (μ.prod _).map (f ∘ Prod.fst) = μ.map f
  rw [← Measure.map_map (measurable_fst.prodMk measurable_const) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

example (d : ℕ) : averagePotential (0 : Measure (Ambient d × Fin 0)) = 0 := by
  simp [averagePotential]

end MathlibExt.Probability.GaussianBlockSphericalPotential.Tests
