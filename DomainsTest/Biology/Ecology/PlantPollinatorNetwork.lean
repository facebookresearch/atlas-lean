/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PlantPollinatorNetwork

/-!
# Tests for the plant–pollinator network definitions

Witnesses for the declarations of `Domains.Biology.Ecology.PlantPollinatorNetwork`:

* the constant rates `1` are admissible, and a network with one plant, one pollinator and zero
  weights is admissible, has the zero solution of the system and no jump from the empty state;
* the pair of Dirac measures at `1 / 2` is a stationary state of the integro-differential system
  with the constant kernels `1`, `gP R = 2 - R` and `gA R = R`, which satisfies the equations of the
  atomic stationary states (`gP (a ψ) = k p`, `gA (p ψ) = h a` with `a = p = 1`, `ψ = 1`);
* the zero measures solve the integro-differential system with the zero initial densities.
-/

open MeasureTheory Set Filter
open Domains.Biology.Ecology.PlantPollinatorNetwork

namespace DomainsTest.Biology.Ecology.PlantPollinatorNetwork

/-- The constant rates `1`. -/
def rates : Rates := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩

example : rates.IsAdmissible where
  nonneg := ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun _ => zero_le_one,
    fun _ => zero_le_one⟩
  bounded := ⟨⟨1, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
  locallyLipschitz :=
    have h : LocallyLipschitzOn (Ici (0 : ℝ)) (fun _ : ℝ => (1 : ℝ)) :=
      (LipschitzWith.const (1 : ℝ)).locallyLipschitz.locallyLipschitzOn
    ⟨h, h, h, h⟩

/-- One plant, one pollinator, zero weights. -/
def network : Network 1 1 := ⟨0, 0, 0⟩

example : network.IsAdmissible := by
  refine ⟨fun i j => ?_, fun i l => ?_, fun j l => ?_⟩ <;> simp [network]

/-- The zero function solves the system from the empty community. -/
example : network.IsOdeSolution rates 0 (fun _ => 0) := by
  refine ⟨rfl, continuousOn_const, fun t _ => ?_⟩
  have : network.field rates (0 : Species 1 1 → ℝ) = 0 := by
    ext a
    rcases a with i | j <;> simp [Network.field]
  rw [this]
  exact hasDerivWithinAt_const _ _ _

/-- No individual, no jump. -/
example (K : ℕ) : network.rateMeasure rates K 0 = 0 := by
  simp [Network.rateMeasure]

/-- One plant individual and no pollinator: the only jumps are the birth and the death of that
individual, each at the rate `1` (the rates are `1` and the weights vanish), so the total jump rate
is `2`. -/
example : network.rateMeasure rates 1 (fun a => if a = Sum.inl 0 then 1 else 0) Set.univ = 2 := by
  have h : ∀ (j : Fin 1), ((if (Sum.inr j : Species 1 1) = Sum.inl 0 then 1 else 0 : ℕ) : ENNReal) = 0 := by
    intro j
    simp
  simp only [Network.rateMeasure, Fin.sum_univ_one, Measure.add_apply, smul_apply, h]
  simp [rates, network, Network.plantResource, Network.pollinatorResource]
  norm_num

/-- A stationary state with two Dirac masses. -/
example : IsStationaryState (fun R => 2 - R) (fun R => R) 1 1 (fun _ _ => 1)
    (Measure.dirac (1 / 2)) (Measure.dirac (1 / 2)) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, fun f _ _ _ => ?_, fun f _ _ _ => ?_⟩
  · rw [Measure.dirac_apply' _ (isClosed_Icc.measurableSet.compl)]
    simp [Set.indicator]
    norm_num
  · rw [Measure.dirac_apply' _ (isClosed_Icc.measurableSet.compl)]
    simp [Set.indicator]
    norm_num
  · simp
    right
    norm_num
  · simp

/-- The zero measures solve the integro-differential system with zero initial densities. -/
example : IsContinuumSolution (fun R => R) (fun R => R) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun t => ⟨inferInstance, inferInstance, by simp, by simp⟩, fun f _ => ?_, ?_, ?_, ?_⟩
  · simp only [integral_zero_measure]
    exact ⟨continuous_const, continuous_const⟩
  · unfold densityMeasure
    simp
  · unfold densityMeasure
    simp
  · intro f _ t
    simp

end DomainsTest.Biology.Ecology.PlantPollinatorNetwork
