/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DynamicComparator
import Mathlib.Tactic

open Cslib.MachineLearning.OnlineExperts Convexity Finset MathlibExt.GameTheory.Regret

-- Over three rounds the free action rotates. A fixed expert loses twice but the switching
-- comparator loses nothing, while a uniformly mixing learner pays exactly the minimax value.
private def rotating (t : ℕ) (i : Fin 3) : Set.Icc (0 : ℝ) 1 := if t % 3 = i then 0 else 1
private noncomputable def fair : Policy (Fin 3) := fun _ _ =>
  StdSimplex.ofWeights (fun _ => 1 / 3) (by intro; norm_num) (by norm_num)

example : (∑ t : Fin 3, (rotating t.val t : ℝ)) = 0 ∧ bestLoss rotating 3 = 2 ∧
    expectedLoss (fun (t : Fin 3) i => (decision fair rotating t.val).weights i)
      (fun t i => (rotating t.val i : ℝ)) = 2 := by
  have each (a : Fin 3) : cumulativeLoss (fun (t : Fin 3) i => (rotating t.val i : ℝ)) a = 2 := by
    fin_cases a <;> norm_num [cumulativeLoss, Fin.sum_univ_succ, rotating]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ, rotating]
  · apply le_antisymm
    · exact (inf'_le _ (mem_univ (0 : Fin 3))).trans (each 0).le
    · exact le_inf' _ _ (fun i _ => (each i).ge)
  · norm_num [expectedLoss, Fin.sum_univ_succ, decision, fair, rotating]

-- Putting all probability on one of two experts cannot guarantee 1/2 against every comparator.
example : ¬ (∀ (l : Bool → Set.Icc (0 : ℝ) 1) (a : Bool),
    (∑ x : Bool, (StdSimplex.single true : StdSimplex ℝ Bool).weights x * (l x : ℝ)) - l a ≤
      1 - 1 / (Fintype.card Bool : ℝ)) := by
  intro h
  have bad := (one_round_guarantee_iff (StdSimplex.single true)).mp h false
  norm_num [StdSimplex.single] at bad

-- For one expert, the exact minimax gap is zero at every horizon.
example (T : ℕ) :
    IsLeast {r : ℝ | ∃ H : Policy Unit, ∀ (l : ℕ → Unit → Set.Icc (0 : ℝ) 1) (g : Fin T → Unit),
      expectedLoss (fun (t : Fin T) x => (decision H l t.val).weights x)
        (fun t x => (l t.val x : ℝ)) - (∑ t : Fin T, (l t.val (g t) : ℝ)) ≤ r} 0 := by
  simpa using least_switching_guarantee Unit T
