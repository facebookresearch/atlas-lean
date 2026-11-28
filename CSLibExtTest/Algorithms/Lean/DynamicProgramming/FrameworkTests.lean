/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

#check Cslib.Algorithms.Lean.DynamicProgramming.DependsOn
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.solution
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.solution_eq
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.eq_solution
#check Cslib.Algorithms.Lean.DynamicProgramming.Problem.existsUnique_solution

def deps3 (x : Fin 3) : List (Fin 3) :=
  if _ : x.val = 0 then [] else [⟨x.val - 1, by have hx := x.isLt; omega⟩]

def step3 (x : Fin 3) (f : (y : Fin 3) → y ∈ deps3 x → ℕ) : ℕ :=
  if h : x.val = 0 then 0
  else f ⟨x.val - 1, by have hx := x.isLt; omega⟩ (by unfold deps3; simp [h]) + 1

def P3 : Cslib.Algorithms.Lean.DynamicProgramming.Problem (Fin 3) ℕ where
  deps := deps3
  wf :=
    Cslib.Algorithms.Lean.DynamicProgramming.Problem.wf_of_size (deps := deps3)
      Fin.val (fun x y hy => by
        unfold deps3 at hy
        by_cases hx : x.val = 0
        · simp [hx] at hy
        · simp [hx] at hy
          subst hy
          have h3 := x.isLt
          show x.val - 1 < x.val
          omega)
  step := step3
  cost := fun _ => 1

example : ∀ j, P3.solution j = j.val := by
  have h : (fun j : Fin 3 => j.val) = P3.solution :=
    P3.eq_solution (g := fun j : Fin 3 => j.val) (fun x => by fin_cases x <;> decide)
  intro j
  rw [← h]

end CslibTest
