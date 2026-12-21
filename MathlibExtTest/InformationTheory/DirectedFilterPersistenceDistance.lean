/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DirectedFilterPersistenceDistance
import Mathlib.Tactic

open InformationTheory Set

-- On three concrete channels both endpoint trajectories can agree, but not the middle.
example : let u := fun i : Fin 3 => (i:ℝ)+4; let v := fun i : Fin 3 => (i:ℝ)+1
    let F := fun H L i (n : ℕ) => (H-u i)*(L-v i)*(L/H)^n
    ∃ H L h l : ℝ,L/H≠l/h ∧ (∀ n≤2,F H L 0 n=F h l 0 n) ∧
      (∀ n≤2,F H L 2 n=F h l 2 n) ∧ ¬∀ n≤2,F H L 1 n=F h l 1 n := by
  intro u v F
  have ord (a : ℝ) : StrictMono (fun i : Fin 3 => (i:ℝ)+a) := by
    intro i j h; have lt : i.val<j.val := h
    have hreal : (i:ℝ)<(j:ℝ) := by exact_mod_cast lt
    dsimp; linarith only [hreal]
  have sep (i j : Fin 3) : 0<v i ∧ v i<u j := by fin_cases i <;> fin_cases j <;> norm_num [u,v]
  obtain ⟨H,L,h,l,_,_,_,_,ne,eq⟩ := (directed_filter_persistence_distance u v
    ⟨ord 4,ord 1⟩ sep).2 0 2 (by decide)
  simp only [one_mul,zero_add] at eq
  exact ⟨H,L,h,l,ne,(eq 0).mpr (Or.inl rfl),(eq 2).mpr (Or.inr rfl),
    fun bad => (by decide : ¬((1:Fin 3)=0 ∨ (1:Fin 3)=2)) ((eq 1).mp bad)⟩
