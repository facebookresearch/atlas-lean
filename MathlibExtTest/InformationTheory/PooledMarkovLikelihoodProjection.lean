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

-- Pooling across time: three independent bits whose probabilities of `false` (the state `0`)
-- are `3/4`, `1/2` and `1/4`. The initial marginal is correct and only the competitor's row at
-- `false` is wrong. The pooled departure weights are `5/4` and `3/4`, the fitted probabilities
-- of moving to `false` are `2/5` and `1/3`, and the gap is `(5/4) · KL(Bern(2/5) ‖ Bern(1/2))`.
private noncomputable def bias : Fin 3 → ℝ := ![3/4, 1/2, 1/4]

private noncomputable def P3 (w : Fin 3 → Bool) : ℝ :=
  ∏ t, if w t then 1 - bias t else bias t

private def triple : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun w := (w 0, w 1, w 2)
  left_inv x := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

private lemma sum3 (f : (Fin 3 → Bool) → ℝ) :
    ∑ w, f w = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← triple.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]; rfl

example :
    let init := fun a => ∑ w, if w 0 = a then P3 w else 0
    let N := fun a b : Bool => ∑ j : Fin 2, ∑ w : Fin 3 → Bool,
      if (w j.castSucc, w j.succ) = (a, b) then P3 w else 0
    let d := fun a => ∑ b, N a b
    let W := fun a b => N a b / d a
    let K := fun a b : Bool => if a then W a b else 1/2
    let path := fun (q : Bool → ℝ) (K : Bool → Bool → ℝ) (w : Fin 3 → Bool) =>
      q (w 0) * ∏ j : Fin 2, K (w j.castSucc) (w j.succ)
    let J := fun q K => ∑ w, P3 w * log (P3 w / path q K w)
    d false = 5/4 ∧ d true = 3/4 ∧ W false false = 2/5 ∧ W true false = 1/3 ∧
      J init K - J init W = 5/4 * (2/5 * log ((2/5) / (1/2)) + 3/5 * log ((3/5) / (1/2))) := by
  intro init N d W K path J
  have hN : N false false = 1/2 ∧ N false true = 3/4 ∧ N true false = 1/4 ∧
      N true true = 1/2 := by
    simp only [N, sum3, Fin.sum_univ_two, Fintype.sum_bool, P3, Fin.prod_univ_three, bias]
    norm_num
  have hd0 : d false = 5/4 := by simp only [d, Fintype.sum_bool]; rw [hN.1, hN.2.1]; norm_num
  have hd1 : d true = 3/4 := by
    simp only [d, Fintype.sum_bool]; rw [hN.2.2.1, hN.2.2.2]; norm_num
  have hW0 : W false false = 2/5 := by simp only [W]; rw [hN.1, hd0]; norm_num
  have hW1 : W false true = 3/5 := by simp only [W]; rw [hN.2.1, hd0]; norm_num
  have hW2 : W true false = 1/3 := by simp only [W]; rw [hN.2.2.1, hd1]; norm_num
  refine ⟨hd0, hd1, hW0, hW2, ?_⟩
  have hp : ∀ w, 0 < P3 w := fun w => Finset.prod_pos fun t _ => by
    fin_cases t <;> cases w _ <;> norm_num [bias]
  have pn : ∑ w, P3 w = 1 := by
    simp only [sum3, Fintype.sum_bool, P3, Fin.prod_univ_three, bias]; norm_num
  have h := InformationTheory.PooledMarkov.pooled_markov_likelihood_projection (n := 2)
    (by decide) P3 hp pn
  have hK : ∀ a, (∀ b, 0 < K a b) ∧ (∑ b, K a b) = 1 := by
    intro a; cases a
    · exact ⟨fun _ => by norm_num [K], by norm_num [K, Fintype.sum_bool]⟩
    · exact h.2.1 true
  have g := (h.2.2.2 init K h.1 hK).2.1
  change J init K - J init W = (∑ a, init a * log (init a / init a)) +
    ∑ a, d a * ∑ b, W a b * log (W a b / K a b) at g
  rw [g]
  have self (x : ℝ) : log (x / x) = 0 := by by_cases hx : x = 0 <;> simp [hx]
  simp only [Fintype.sum_bool, self, mul_zero, add_zero, zero_add, K, ↓reduceIte,
    Bool.false_eq_true]
  rw [hd0, hW0, hW1]; ring
