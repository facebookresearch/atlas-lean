/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugWindowTumorControlExistsUniqueIsState

/-!
# Tests for well-posedness of the tumor-density state equation

A constant nonzero supply on a spatial interval admits a state with nonzero initial data.
For zero initial data, every state has zero density and spatial gradient almost everywhere.
-/

open Set Filter MeasureTheory Metric
open Domains.Biology.CancerGenomics.DrugWindowTumorControl
open WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

namespace DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsUniqueIsState

private noncomputable def intervalModel (initial : ℝ) : Model 1 where
  Ω := ball 0 1
  k := fun _ => 1
  d := fun s => -s
  sThreshold := 0
  M₀ := 1
  y₀ := fun _ => initial
  T := 1

private theorem intervalModel_hypotheses (initial : ℝ) : (intervalModel initial).Hypotheses where
  isOpen_Ω := isOpen_ball
  isBounded_Ω := isBounded_ball
  measurable_k := measurable_const
  k_bounds := ⟨1, 1, one_pos, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  memLp_y₀ := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    change MemLp (fun _ : EuclideanSpace ℝ (Fin 1) => initial) 2
      (volume.restrict (ball 0 1))
    exact memLp_const initial
  growth_sign := fun s hs => by
    change s ≠ 0 at hs
    change -s * (s - 0) < 0
    nlinarith [sq_pos_of_ne_zero hs]
  lipschitzOnWith_d := fun _ => ⟨1, (LipschitzWith.of_dist_le_mul fun x y => by
    change dist (-x) (-y) ≤ ((1 : NNReal) : ℝ) * dist x y
    simp [dist_neg_neg]).lipschitzOnWith⟩
  M₀_pos := one_pos
  T_pos := one_pos

private theorem constant_supply_memLp (initial : ℝ) :
    MemLp (fun _ : ℝ => (2 : ℝ)) 2 (volume.restrict (Ioo 0 (intervalModel initial).T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  exact memLp_const 2

example : ∃ y g, (intervalModel 1).IsState (fun _ => 2) y g :=
  (existsUnique_isState _ (intervalModel_hypotheses 1) (constant_supply_memLp 1)).1

example {y : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hy : (intervalModel 0).IsState (fun _ => 2) y g) :
    Function.uncurry y =ᵐ[volume.restrict (cylinder (intervalModel 0).Ω 1)] 0 ∧
      Function.uncurry g =ᵐ[volume.restrict (cylinder (intervalModel 0).Ω 1)] 0 := by
  have hzero : (intervalModel 0).IsState (fun _ => 2) (fun _ _ => 0) (fun _ _ => 0) :=
    isWeakSolution_zero (Eventually.of_forall fun _ => rfl)
  exact (existsUnique_isState _ (intervalModel_hypotheses 0) (constant_supply_memLp 0)).2
    y g _ _ hy hzero

end DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsUniqueIsState
