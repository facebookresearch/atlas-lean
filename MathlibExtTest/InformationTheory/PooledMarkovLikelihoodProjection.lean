/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PooledMarkovLikelihoodProjection

open InformationTheory.PooledMarkov Real Finset

-- A uniform law on binary pairs has a fair initial bit. Thus a model with a biased
-- initial law has strictly greater forward divergence than the fitted model.
example : let P := fun _w : Fin 2 → Bool => (1/4:ℝ)
    let q := fun a : Bool => if a then (3/4:ℝ) else 1/4
    let K := fun _ _ : Bool => (1/2:ℝ)
    let init := fun a => ∑ w, if w 0 = a then P w else 0
    let count := fun a b : Bool => ∑ j : Fin 1, ∑ w,
      if (w j.castSucc,w j.succ) = (a,b) then P w else 0
    let W := fun a b => count a b / ∑ y,count a y
    let J := fun (p : Bool → ℝ) (k : Bool → Bool → ℝ) => ∑ w : Fin 2 → Bool,
      P w * log (P w/(p (w 0)*∏ j : Fin 1,k (w j.castSucc) (w j.succ)))
    J init W < J q K := by
  intro P q K init count W J
  have hp : (∑ w, P w) = 1 := by norm_num [P, nsmul_eq_mul]
  have h := (pooled_markov_likelihood_projection (n := 1) (by decide) P (by simp [P]) hp).2.2.2 q K
    ⟨fun a => by cases a <;> norm_num [q],by norm_num [q,Fintype.sum_bool]⟩
    (fun a => ⟨by simp [K],by norm_num [K,Fintype.sum_bool]⟩)
  change _ ∧ _ ∧ J init W ≤ J q K ∧ (J q K = J init W ↔ q = init ∧ K = W) at h
  apply lt_of_le_of_ne h.2.2.1
  intro eq
  have hi := (h.2.2.2.mp eq.symm).1
  have equal : init true = init false := by
    let flip : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
      ⟨fun w i => !(w i), fun w i => !(w i), fun w => by funext i; simp,
        fun w => by funext i; simp⟩
    have z := flip.sum_comp (fun w : Fin 2 → Bool => if w 0 = true then P w else 0)
    change (∑ w : Fin 2 → Bool, if !(w 0) = true then (1/4:ℝ) else 0) = init true at z
    rw [←z];dsimp only [init,P];apply sum_congr rfl;intro w _
    cases h : w 0 <;> simp
  rw [←hi] at equal;norm_num [q] at equal
