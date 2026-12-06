/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoPhaseSharpInterface

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-phase sharp-interface conditions of the multiphase tumour model

The double well and the reduced mobility at concrete points, the interface profile and the
surface tension, and a non-vacuity witness of the multiphase interface conditions (3.36) for the
two-phase choices: one space dimension, $\chi_\sigma = 1$, $\chi_\varphi = \frac12$, $\beta = 1$,
curvature $\kappa = 1$, normal velocity $\mathcal V = -1$, unit bare mobilities and nutrient
mobility, at rest ($v = 0$) with a pressure jump $\gamma$, a nutrient jump $1$ and unit normal
derivatives of $\tilde\mu$ and $\sigma$ on the tumour side. The reduction theorem turns it into
a witness of the two-phase conditions (3.38).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.TwoPhaseSharpInterface

open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

example : twoPhasePotential 0 = 1 / 4 := by norm_num [twoPhasePotential]

example : twoPhasePotential 1 = 0 ∧ twoPhasePotential (-1) = 0 := by
  norm_num [twoPhasePotential]

example : productPotential (twoPhaseState 0) = 1 / 4 := by
  rw [productPotential_twoPhaseState]
  norm_num [twoPhasePotential]

example (s : ℝ) : twoPhaseMobility (fun _ => 1) (fun _ => 1) s = 2 := by
  norm_num [twoPhaseMobility]

example : interfaceProfile 0 = 0 := interfaceProfile_zero

example (z : ℝ) : deriv interfaceProfile z ^ 2 / 2 = twoPhasePotential (interfaceProfile z) :=
  deriv_interfaceProfile_sq z

example : surfaceTension = 2 * √2 / 3 := surfaceTension_eq

/-- Host-side traces: pressure `0`, at rest, `μ̃ = (γ - 1/2)/2`, no nutrient, zero gradients. -/
noncomputable def hostTrace : TwoPhaseTrace 1 where
  p := 0
  v := 0
  μ := (surfaceTension - 1 / 2) / 2
  σ := 0
  gradμ := 0
  gradσ := 0

/-- Tumour-side traces: pressure `γ`, at rest, `μ̃ = (γ - 1/2)/2`, nutrient `1`, unit normal
derivatives of `μ̃` and `σ`. -/
noncomputable def tumourTrace : TwoPhaseTrace 1 where
  p := surfaceTension
  v := 0
  μ := (surfaceTension - 1 / 2) / 2
  σ := 1
  gradμ := fun _ => 1
  gradσ := fun _ => 1

/-- **Non-vacuity of the multiphase interface conditions.** The lifted traces satisfy the
conditions (3.36) between the host phase `0` and the tumour phase `1` for the two-phase chemical
energy with `χσ = 1`, `χφ = 1/2`, the bare-mobility tensor of unit bare mobilities, unit
nutrient mobility, `β = κ = 1`, `γ = surfaceTension`, `V = -1` and `ν = (1)`. -/
theorem multiphase_witness :
    IsSharpInterfaceJump (twoPhaseChemicalEnergy 1 (1 / 2))
      (fun u _ => bareMobilityTensor ![fun _ => (1 : ℝ), fun _ => 1] u)
      (fun u _ => !![(fun _ => (1 : ℝ)) (u 1 - u 0)]) 1 surfaceTension 1 (-1) ![1] 0 1
      (hostTrace.lift 1) (tumourTrace.lift 1) := by
  have hN : ∀ (u : Fin 2 → ℝ) (s : Fin 1 → ℝ),
      chemSpecies (twoPhaseChemicalEnergy 1 (1 / 2)) u s = ![s 0 + u 0] := by
    intro u s
    funext m
    fin_cases m
    simpa using chemSpecies_twoPhaseChemicalEnergy 1 (1 / 2) u s
  refine
    { velocity_jump := ?_
      pressure_jump := ?_
      chemPot_jump := rfl
      speciesPot_jump := ?_
      gibbsThomson := ?_
      phase_velocity := ?_
      species_velocity := ?_ }
  · simp [TwoPhaseTrace.lift, hostTrace, tumourTrace]
  · simp [TwoPhaseTrace.lift, hostTrace, tumourTrace]
  · simp only [hN, TwoPhaseTrace.lift, hostTrace, tumourTrace]
    simp
  · simp only [hN, TwoPhaseTrace.lift, hostTrace, tumourTrace, tangentProj, twoPhaseChemicalEnergy]
    simp
    ring
  · intro l
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      norm_num [TwoPhaseTrace.lift, hostTrace, tumourTrace, bareMobilityTensor, Fin.sum_univ_two]
  · intro m
    fin_cases m
    simp [TwoPhaseTrace.lift, hostTrace, tumourTrace]

/-- **Non-vacuity of the two-phase interface conditions.** The reduction theorem applied to the
multiphase witness. -/
theorem twoPhase_witness :
    IsTwoPhaseSharpInterface 1 (1 / 2) 1 1 (-1) (twoPhaseMobility (fun _ => 1) (fun _ => 1))
      (fun _ => 1) ![1] hostTrace tumourTrace :=
  isTwoPhaseSharpInterface_of_isSharpInterfaceJump one_ne_zero (by norm_num) (by norm_num)
    multiphase_witness

end DomainsTest.Biology.CancerGenomics.TwoPhaseSharpInterface
