/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.MacroscopicCircadianClock
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.Physiology.MacroscopicCircadianClock

open Domains.Biology.Physiology.MacroscopicCircadianClock

private def testParams : Params where
  α₀ := 2
  δ := 1
  G := 3
  I₀ := 1
  p := 1
  D := 0
  γ := 15
  K := 32
  β := 0
  ω₀ := 0
  σ := 1
  A₁ := 1
  A₂ := 1
  βL₁ := 0
  βL₂ := 0
  alpha0_pos := by norm_num
  delta_pos := by norm_num
  gain_pos := by norm_num
  intensity_pos := by norm_num
  exponent_pos := by norm_num
  noise_nonneg := by norm_num
  width_pos := by norm_num

example : lightActivation testParams 0 = 0 := by
  norm_num [lightActivation, testParams, Real.rpow_one]

example : lightActivation testParams 1 = 1 := by
  norm_num [lightActivation, testParams, Real.rpow_one]

example : processedLight testParams 1 (1 / 2) = 3 / 2 := by
  norm_num [processedLight, lightActivation, testParams, Real.rpow_one]

example : firstOrderParameter (1 / 2) 0 = (1 / 2 : ℂ) := by
  simp [firstOrderParameter]

-- In darkness, coupling cancels amplitude damping, giving a genuine solution
-- on the entire real line. The interval is maximal regardless of behavior off it.
private theorem darkEquilibrium : IsMacroscopicClock testParams (fun _ => 0) Set.univ
    (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, ⟨⟨0, Set.mem_univ _⟩, Set.ordConnected_univ, ?_⟩, ?_⟩
  · intro t _
    have nDeriv : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 Set.univ t :=
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    have rDeriv : HasDerivWithinAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 Set.univ t :=
      (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt
    norm_num [Set.mem_Ioc, testParams, lightActivation, processedLight, Real.rpow_one,
      nDeriv, rDeriv]
  · intro I _ _ _ hIJ _ _ _ _
    exact Set.Subset.antisymm (Set.subset_univ I) hIJ

example (J : Set ℝ) (n ψ : ℝ → ℝ) :
    ¬ IsMacroscopicClock testParams (fun _ => 0) J n (fun _ => 0) ψ := by
  intro h
  obtain ⟨t, ht⟩ := h.2.1.1
  exact (lt_irrefl (0 : ℝ)) (h.2.1.2.2 t ht).1.1

example : ¬ IsMacroscopicClock testParams (fun _ => 0) (Set.Icc 0 1)
    (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) := by
  intro h
  have extended := h.2.2 Set.univ (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0)
    (Set.subset_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hEq := extended darkEquilibrium.2.1
  have hTwo : (2 : ℝ) ∈ Set.Icc 0 1 := hEq ▸ Set.mem_univ 2
  norm_num at hTwo

end DomainsTest.Biology.Physiology.MacroscopicCircadianClock
