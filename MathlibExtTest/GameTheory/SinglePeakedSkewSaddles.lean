/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SinglePeakedSkewSaddles
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix MathlibExt.GameTheory.SkewPureSaddles

-- Strict signs change just once per column although the magnitudes need not be single-peaked.
private def M : Matrix (Fin 4) (Fin 4) ℝ := !![0,-3,-1,-2; 3,0,-1,-1; 1,1,0,-1; 2,1,1,0]

private theorem skew_M : Mᵀ = -M := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]

private theorem signs (i j : Fin 4) : 0 ≤ M i j ↔ j ≤ i := by
  fin_cases i <;> fin_cases j <;> norm_num [M]

example : (∀ j, Set.OrdConnected {i | 0 ≤ M i j}) ∧ ¬ SinglePeakedColumns M := by
  constructor
  · intro j; have e : {i | 0 ≤ M i j} = Set.Ici j := Set.ext fun i => signs i j
    rw [e]; infer_instance
  · intro peak; obtain ⟨p,up,down⟩ := peak 0
    by_cases h : (2 : Fin 4) ≤ p
    · have le := up (a := (1 : Fin 4)) (b := 2) (by change 1 ≤ p; omega) h (by decide)
      norm_num [M] at le
    · have le := down (a := (2 : Fin 4)) (b := 3) (by change p ≤ 2; omega)
          (by change p ≤ 3; omega) (by decide)
      norm_num [M] at le

example (r c : Fin 4) : IsSaddlePointOn Set.univ Set.univ (-M) r c ↔ r = 3 ∧ c = 3 := by
  rw [saddle_iff_unbeaten skew_M]
  simp only [signs]; constructor
  · rintro ⟨a,b⟩; have := a 3; have := b 3; constructor <;> omega
  · rintro ⟨rfl,rfl⟩; constructor <;> intro j <;> omega

-- All three columns have a genuine interior peak. The pure strategy is also a mixed solution.
private def hill : Matrix (Fin 3) (Fin 3) ℝ := !![0,-2,-1; 2,0,1; 1,-1,0]

private theorem hill_peaked : SinglePeakedColumns hill := by
  intro c; refine ⟨1,?_,?_⟩
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> fin_cases c <;> norm_num [hill, Set.mem_Iic] at *
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> fin_cases c <;> norm_num [hill, Set.mem_Ici] at *

example : MathlibExt.GameTheory.IsSymmetricZeroSumSolution (-hill) (Convexity.StdSimplex.single 1) := by
  have skew : hillᵀ = -hill := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [hill]
  obtain ⟨z,hs,hm⟩ := exists_pure_solution skew hill_peaked
  have nonneg := ((saddle_iff_unbeaten skew z z).mp hs).1 1
  have e : z = 1 := by fin_cases z <;> norm_num [hill] at *
  exact e ▸ hm

-- With ties, the two players can pick different actions at a saddle.
private def tie : Matrix (Fin 3) (Fin 3) ℝ := !![0,-2,-2; 2,0,0; 2,0,0]

example : IsSaddlePointOn Set.univ Set.univ (-tie) 1 2 := by
  have skew : tieᵀ = -tie := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [tie]
  rw [saddle_iff_unbeaten skew]; constructor <;> intro j <;> fin_cases j <;> norm_num [tie]

private def cycle : Matrix (Fin 3) (Fin 3) ℝ := !![0,-1,1; 1,0,-1; -1,1,0]

example : ¬ ∃ r c, IsSaddlePointOn Set.univ Set.univ (-cycle) r c := by
  have skew : cycleᵀ = -cycle := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle]
  have next (c : Fin 3) : 0 < cycle (c+1) c := by fin_cases c <;> norm_num [cycle]
  exact fun h => (exists_saddle_iff skew).1.mp h fun c => ⟨c+1,next c⟩
