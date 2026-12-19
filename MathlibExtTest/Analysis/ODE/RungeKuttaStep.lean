/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.RungeKuttaStepComparison

open MathlibExt.Analysis.ODE.ImplicitRungeKutta
open MetaMathlibExt.ODE (IsThetaStep)

private def tableau : ButcherTableau 2 where
  a := !![0, 1; 0, 0]
  b := ![2, 3]
  c := ![1, 3]

private def field (τ x : ℝ) : ℝ := τ + x

-- At h = -1 the two stage clocks are 1 and -1. In particular the first
-- state uses the second derivative at the second node, not the first node.
private theorem stages : tableau.IsStageSolution field 2 4 (-1) ![1, 4] := by
  intro i
  fin_cases i <;> norm_num [tableau, field, Fin.sum_univ_two, smul_eq_mul]

private theorem derivatives : tableau.IsDerivativeSolution field 2 4 (-1) ![2, 3] := by
  intro i
  fin_cases i <;>
    norm_num [tableau, field, ButcherTableau.statesOfDerivatives,
      ButcherTableau.derivativesOfStates, Fin.sum_univ_two, smul_eq_mul]

example : ((tableau.stageSolutionEquiv field 2 4 (-1)) ⟨![1, 4], stages⟩).1 = ![2, 3] ∧
    ((tableau.stageSolutionEquiv field 2 4 (-1)).symm ⟨![2, 3], derivatives⟩).1 = ![1, 4] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [tableau, field, ButcherTableau.stageSolutionEquiv,
      ButcherTableau.statesOfDerivatives, ButcherTableau.derivativesOfStates,
      Fin.sum_univ_two, smul_eq_mul]

-- Verify a legal update through the derivative equations. Unequal weights
-- detect exchanging the weights between the two stages.
example : tableau.IsStep field 2 4 (-1) (-9) := by
  apply ButcherTableau.isStep_iff_derivatives.2
  exact ⟨![2, 3], derivatives, by
    norm_num [tableau, ButcherTableau.derivativeStep, Fin.sum_univ_two, smul_eq_mul]⟩

-- At the singular implicit Euler step the output relation is empty from
-- one, but from zero both zero and one are legal outputs.
example : ¬∃ z : ℝ, implicitEulerRK.IsStep (fun _ x => x) 0 1 1 z := by
  rintro ⟨z, hz⟩
  have he := implicitEulerRK_isStep_iff_theta.1 hz
  norm_num [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul] at he

example : implicitEulerRK.IsStep (fun _ (x : ℝ) => x) 0 0 1 0 ∧
    implicitEulerRK.IsStep (fun _ (x : ℝ) => x) 0 0 1 1 := by
  constructor <;> apply implicitEulerRK_isStep_iff_theta.2 <;>
    norm_num [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul]

example : implicitTrapezoidalRK.IsStep field 2 4 (-1) (1 / 3) := by
  apply implicitTrapezoidalRK_isStep_iff_theta.2
  norm_num [MetaMathlibExt.ODE.IsThetaStep, field, smul_eq_mul]

-- Time augmentation sends both possible outputs to augmented outputs with
-- the same advanced clock; the relation does not choose one of them.
example : ∀ z : ℝ, implicitEulerRK.IsStep (fun _ => autonomize (fun _ x => x))
    0 (0, 0) 1 (1, z) := by
  intro z
  have hc : implicitEulerRK.HasRowSumNodes := by
    intro i
    fin_cases i
    norm_num [implicitEulerRK]
  have hb : implicitEulerRK.IsConsistent := by
    norm_num [ButcherTableau.IsConsistent, implicitEulerRK]
  apply (ButcherTableau.isStep_autonomize_iff hc hb).2
  refine ⟨by norm_num, implicitEulerRK_isStep_iff_theta.2 ?_⟩
  norm_num [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul]

-- A legal augmented step can have the wrong clock when the weights sum to
-- two even though the nodes are the row sums.
example :
    let T : ButcherTableau 1 := ⟨!![0], ![2], ![0]⟩
    T.IsStep (fun _ => autonomize (fun _ (_ : ℝ) => 0)) 3 (3, 7) 1 (5, 7) ∧
      ¬T.IsConsistent := by
  intro T
  let f (_ _ : ℝ) : ℝ := 0
  have hG : T.IsStageSolution (fun _ => autonomize f) 3 (3, 7) 1 (fun _ => (3, 7)) := by
    intro i
    fin_cases i
    simp [T]
  have hstep : T.IsStep (fun _ => autonomize f) 3 (3, 7) 1 (5, 7) := by
    refine ⟨fun _ => (3, 7), hG, ?_⟩
    apply Prod.ext
    · rw [T.fst_step_autonomize]
      norm_num [T]
    · simp [ButcherTableau.step, autonomize, T, f]
  refine ⟨hstep, fun hb => ?_⟩
  have he := (T.isConsistent_iff_clock_of_isStep hstep (by norm_num)).1 hb
  norm_num at he
