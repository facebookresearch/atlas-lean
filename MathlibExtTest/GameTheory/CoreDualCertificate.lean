/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoreDualCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore

-- Each singleton can serve itself for 2, but serving both costs 5. The singleton cover
-- therefore certifies a shortfall of 1. No sign restriction on candidate charges is used.
open Classical in
private noncomputable def twoClients : CoopGame (Fin 2) where
  charFun S := if S = Set.univ then 5 else if S = ∅ then 0 else 2
  empty := by simp [Set.empty_ne_univ]

private def singles (S : Finset (Fin 2)) : ℝ := if S.card = 1 then 1 else 0

private theorem cover : IsBalancedWeights singles := by
  have he (i : Fin 2) : univ.filter (fun S : Finset (Fin 2) => i ∈ S) = {{i}, univ} := by
    revert i; decide
  have hn (i : Fin 2) : ({i} : Finset (Fin 2)) ≠ univ := by revert i; decide
  refine ⟨by simp [singles], fun S => ?_, fun i => ?_⟩
  · by_cases h : S.card = 1 <;> norm_num [singles, h]
  · rw [he, sum_pair (hn i)]
    norm_num [singles, Finset.card_univ]

private theorem singletonCost : ∑ S : Finset (Fin 2), singles S * twoClients.charFun ↑S = 4 := by
  have he : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  have h0 : ({(0 : Fin 2)} : Set (Fin 2)) ≠ Set.univ := by
    intro h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  have h1 : ({(1 : Fin 2)} : Set (Fin 2)) ≠ Set.univ := by
    intro h
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  rw [he]
  norm_num [singles, twoClients, h0, h1, Finset.card_univ, Finset.insert_comm]

example : ¬ ∃ x : Fin 2 → ℝ, IsGammaCore twoClients 1 x := by
  apply (no_costCore_iff_exists_certificate twoClients).mpr
  refine ⟨singles, cover, ?_⟩
  rw [singletonCost]
  norm_num [twoClients]

-- Weak duality applies to a primal-feasible point even without full cost recovery.
example (x : Fin 2 → ℝ) (h : ∀ S : Finset (Fin 2), (∑ i ∈ S, x i) ≤ twoClients.charFun ↑S) :
    (∑ i, x i) ≤ 4 := by
  simpa only [singletonCost] using cover.total_le_weightedCost twoClients x h

-- A negative cost allows a feasible negative charge. A dual solution attaining equality
-- cannot be a certificate of infeasibility.
open Classical in
private noncomputable def rebate : CoopGame (Fin 1) where
  charFun S := if 0 ∈ S then -2 else 0
  empty := by simp

example : ∀ w : Finset (Fin 1) → ℝ, IsBalancedWeights w →
    rebate.charFun Set.univ ≤ ∑ S, w S * rebate.charFun ↑S := by
  apply (exists_costCore_iff rebate).mp
  refine ⟨fun _ => -2, ⟨by norm_num [rebate, Fin.sum_univ_one], fun S => ?_⟩⟩
  have he : ∀ T : Finset (Fin 1), T = ∅ ∨ T = univ := by decide
  rcases he S with rfl | rfl <;> norm_num [rebate, Fin.sum_univ_one]
