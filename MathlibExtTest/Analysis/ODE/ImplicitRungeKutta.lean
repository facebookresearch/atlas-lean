/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ImplicitRungeKutta

open MathlibExt.Analysis.ODE
open MathlibExt.Analysis.ODE.ImplicitRungeKutta

-- Trapezoidal is diagonally implicit, whereas a nonzero upper entry is fully implicit.
example : implicitTrapezoidalRK.IsDiagonallyImplicit := by
  constructor
  · intro hA
    have hdiag := hA (1 : Fin 2) 1 le_rfl
    norm_num [implicitTrapezoidalRK] at hdiag
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [implicitTrapezoidalRK]

example : ({ implicitTrapezoidalRK with a := !![0, 1; 0, 0] }).IsFullyImplicit := by
  intro hA
  have habove := hA (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  change (1 : ℝ) = 0 at habove
  exact one_ne_zero habove

private def chainedStages : ButcherTableau 3 where
  a := !![0, 0, 0; 1, 0, 0; 0, 1, 0]
  b := fun _ => 0
  c := fun _ => 0

-- After two substitutions, row 0 is preserved and the unfilled row 2 still contains y.
example : chainedStages.explicitStageRow (fun _ (x : ℝ) => x) 0 2 1 2 = ![2, 4, 2] := by
  funext i
  fin_cases i <;>
    norm_num [chainedStages, ButcherTableau.explicitStageRow, Fin.sum_univ_three, smul_eq_mul]

-- The third substitution uses row 1, not the initial value or a zero-filled state.
example : chainedStages.explicitStageRow (fun _ (x : ℝ) => x) 0 2 1 3 = ![2, 4, 6] := by
  funext i
  fin_cases i <;>
    norm_num [chainedStages, ButcherTableau.explicitStageRow, Fin.sum_univ_three, smul_eq_mul]

-- At h = 1 on x' = x from state zero, implicit Euler has different solutions and updates.
example : ∃ g₀ g₁ : Fin 1 → ℝ,
    g₀ ≠ g₁ ∧ implicitEulerRK.IsStageSolution (fun _ x => x) 0 0 1 g₀ ∧
    implicitEulerRK.IsStageSolution (fun _ x => x) 0 0 1 g₁ ∧
    implicitEulerRK.step (fun _ x => x) 0 0 1 g₀ ≠
      implicitEulerRK.step (fun _ x => x) 0 0 1 g₁ := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro heq
    exact zero_ne_one (congrFun heq (0 : Fin 1))
  · intro i
    fin_cases i
    norm_num [implicitEulerRK, smul_eq_mul]
  · intro i
    fin_cases i
    norm_num [implicitEulerRK, smul_eq_mul]
  · norm_num [ButcherTableau.step, implicitEulerRK, smul_eq_mul]

-- The same field and step from state one instead have no stage solution.
example : ¬ ∃ g : Fin 1 → ℝ, implicitEulerRK.IsStageSolution (fun _ x => x) 0 1 1 g := by
  rintro ⟨g, hg⟩
  have heq : g 0 = 1 + g 0 := by
    simpa [implicitEulerRK, smul_eq_mul] using hg 0
  have hcancel : (0 : ℝ) + g 0 = 1 + g 0 := by simpa only [zero_add] using heq
  exact zero_ne_one (add_right_cancel hcancel)

-- Two stage-state witnesses for a field that depends on both time and state.
example : implicitMidpointRK.IsStageSolution (fun τ x : ℝ => τ + x) 0 1 1
      (fun _ => 5 / 2) ∧
    implicitMidpointRK.step (fun τ x : ℝ => τ + x) 0 1 1 (fun _ => 5 / 2) = 4 := by
  constructor
  · intro i
    fin_cases i
    norm_num [implicitMidpointRK, smul_eq_mul]
  · norm_num [ButcherTableau.step, implicitMidpointRK, smul_eq_mul]

example : implicitTrapezoidalRK.IsStageSolution (fun τ x : ℝ => τ + x) 0 1 1 ![1, 4] ∧
    implicitTrapezoidalRK.step (fun τ x : ℝ => τ + x) 0 1 1 ![1, 4] = 4 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [implicitTrapezoidalRK, Fin.sum_univ_two, smul_eq_mul]
  · norm_num [ButcherTableau.step, implicitTrapezoidalRK, Fin.sum_univ_two, smul_eq_mul]

-- An existing implicit midpoint solution can be lifted without a solvability hypothesis on f.
example (f : ℝ → ℝ → ℝ) (t y h : ℝ) (g : Fin 1 → ℝ)
    (hg : implicitMidpointRK.IsStageSolution f t y h g) :
    let G : Fin 1 → ℝ × ℝ := fun i => (t + implicitMidpointRK.c i * h, g i)
    implicitMidpointRK.IsStageSolution (fun _ => autonomize f) t (t, y) h G ∧
      implicitMidpointRK.step (fun _ => autonomize f) t (t, y) h G =
        (t + h, implicitMidpointRK.step f t y h g) := by
  let G : Fin 1 → ℝ × ℝ := fun i => (t + implicitMidpointRK.c i * h, g i)
  have hc : implicitMidpointRK.HasRowSumNodes := by
    intro i
    fin_cases i
    norm_num [implicitMidpointRK]
  have hb : implicitMidpointRK.IsConsistent := by
    norm_num [ButcherTableau.IsConsistent, implicitMidpointRK]
  have hG : implicitMidpointRK.IsStageSolution (fun _ => autonomize f) t (t, y) h G :=
    (implicitMidpointRK.isStageSolution_autonomize_iff f t y h hc G).mpr ⟨fun _ => rfl, hg⟩
  exact ⟨hG, implicitMidpointRK.step_autonomize f t y h hc hb hG⟩

private def eulerWithNode (c : ℝ) : ButcherTableau 1 where
  a := RungeKutta.eulerRK.a
  b := RungeKutta.eulerRK.b
  c := fun _ => c

private theorem eulerWithNode_isExplicit (c : ℝ) : (eulerWithNode c).IsExplicit :=
  RungeKutta.eulerRK.lower

-- Row-sum nodes give the native step for any real h.
example (f : ℝ → ℝ → ℝ) (t y h : ℝ) :
    (eulerWithNode 0).step f t y h ((eulerWithNode 0).explicitStages f t y h) =
      RungeKutta.rkStep RungeKutta.eulerRK f t y h := by
  have hA := eulerWithNode_isExplicit 0
  have hc : (eulerWithNode 0).HasRowSumNodes := by
    intro i
    fin_cases i
    simp [eulerWithNode, RungeKutta.eulerRK]
  exact (eulerWithNode 0).step_eq_rkStep f t y h hA hc
    ((eulerWithNode 0).isStageSolution_explicitStages f t y h hA)

-- At h = -1, the independent node changes the step by c for the field f(τ, x) = τ.
example (c : ℝ) :
    ∃! g : Fin 1 → ℝ, (eulerWithNode c).IsStageSolution (fun τ _ => τ) 0 0 (-1) g :=
  (eulerWithNode c).existsUnique_stageSolution (fun τ _ => τ) 0 0 (-1)
    (eulerWithNode_isExplicit c)

example (c : ℝ) :
    (eulerWithNode c).step (fun τ _ => τ) 0 0 (-1)
        ((eulerWithNode c).explicitStages (fun τ _ => τ) 0 0 (-1)) =
      RungeKutta.rkStep RungeKutta.eulerRK (fun τ _ => τ) 0 0 (-1) + c := by
  rw [RungeKutta.euler_step]
  simp [ButcherTableau.step, eulerWithNode, RungeKutta.eulerRK, smul_eq_mul]
