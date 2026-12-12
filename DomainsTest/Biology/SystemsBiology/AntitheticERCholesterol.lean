/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.AntitheticERCholesterol
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of the controller identity, steady states, and the two obstructions. -/

open AntitheticERCholesterol MvPolynomial

namespace AntitheticERCholesterolTest

-- Read the two controller equations directly from a trajectory of the full vector field.
example {k p : ℕ → ℝ} {μ θ η α ldl t : ℝ} {x : ℝ → Fin 13 → ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (massAction k p μ θ η α ldl (x t) i) t) :
    HasDerivAt (fun s ↦ x s 1 - x s 0) (θ * x t 7 - μ) t :=
  hasDerivAt_controllerDifference (η := η) (hc := hx 1) (hsci := hx 0)

-- Same rates and different positive LDL inputs. The four set points stay (2, 2, 3, 1),
-- while all nine other concentrations change.
example : massAction (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1 1 (2 : ℝ)
    ![1, 2, 1, 1, 1/2, 1, 3, 2, 2, 1/2, 2, 1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [massAction]

example : massAction (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1 1 (3 : ℝ)
    ![1/2, 4, 1/2, 1/2, 1/3, 1, 3, 2, 2, 1/4, 4, 1/2, 1/2] = 0 := by
  funext i
  fin_cases i <;> norm_num [massAction]

-- Unequal rates distinguish the denominators and the two source fluxes.
example {ldl : ℝ} {x : Fin 13 → ℝ}
    (hx : massAction (fun n ↦ (n : ℝ)) (fun _ ↦ 1) 6 2 1 3 ldl x = 0) :
    x 7 = 3 ∧ x 8 = 21 / 8 ∧ x 6 = 51 / 5 ∧ x 5 = 33 / 4 := by
  have hs := steadyState_setPoints (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  convert hs using 1 <;> norm_num

-- Consequently the contracted ideal differs from the proposed principal ideal.
example : Ideal.comap (rename (R := ℝ) (![7, 13] : Fin 2 → Fin 14)).toRingHom
      (Ideal.span (Set.range unitRatePolynomials)) ≠ Ideal.span {X (0 : Fin 2) - 1} := by
  intro heq
  obtain ⟨hmem, hnot⟩ := unitRate_input_witness
  exact hnot (heq ▸ hmem)

open MathlibExt.Biology.Dynamics.ComplexBalanced in
example {ρ : Type*} (N : ReactionNetwork (Fin 14) ρ) [Finite N.complexes]
    (hm : Nat.card N.complexes = 23) (hl : N.numLinkageClasses = 2) : N.deficiency ≠ 6 := by
  have h := seven_le_deficiency_of_counts N hm hl
  omega

end AntitheticERCholesterolTest
