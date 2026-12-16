/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
import Mathlib.Tactic

/-! # Regret bound for the cyclic expert policy -/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Finset MathlibExt.GameTheory.Regret

private theorem cyclic_upper {n : ℕ} [NeZero n] (l : ℕ → Fin n → Set.Icc (0 : ℝ) 1) (T : ℕ)
    (i : Fin n) : (∑ t : Fin T, (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : ℝ)) ≤
      (∑ t : Fin T, (l t i : ℝ)) + ((T : ℝ) - (T / n : ℕ)) := by
  classical
  let time (k : Fin (T / n)) : Fin T := ⟨k.val * n + i.val, by
    calc k.val * n + i.val < k.val * n + n := Nat.add_lt_add_left i.isLt _
         _ = (k.val + 1) * n := (Nat.succ_mul ..).symm
         _ ≤ T := (Nat.mul_le_mul_right n k.isLt).trans (Nat.div_mul_le_self ..)⟩
  have inject : Function.Injective time := by
    intro k m h; apply Fin.ext
    have eq : k.val * n + i.val = m.val * n + i.val := congrArg Fin.val h
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (Nat.add_right_cancel eq)
  let S := univ.image time
  have hit (t : Fin T) (h : t ∈ S) : (⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp h; apply Fin.ext
    simp [time, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  have one (t : Fin T) : (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : ℝ) ≤
      (l t i : ℝ) + if t ∈ S then 0 else 1 := by
    by_cases h : t ∈ S
    · simp [h, hit t h]
    · rw [ite_eq_right h]
      linarith [(l t i).property.1, (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩).property.2]
  have sum := sum_le_sum (s := univ) fun t _ => one t
  rw [sum_add_distrib] at sum
  have c : S.card = T / n := by simp [S, card_image_of_injective _ inject]
  have indicator : (∑ t : Fin T, if t ∈ S then (0 : ℝ) else 1) = (T : ℝ) - (T / n : ℕ) := by
    have flip (t : Fin T) : (if t ∈ S then (0 : ℝ) else 1) = if t ∉ S then 1 else 0 := by
      by_cases h : t ∈ S <;> simp [h]
    simp_rw [flip]; rw [sum_boole]
    have e : univ.filter (fun t : Fin T => t ∉ S) = univ \ S := by ext; simp
    rw [e, card_sdiff_of_subset (subset_univ _), Nat.cast_sub (card_le_card (subset_univ _)), c]
    simp
  simpa only [indicator] using sum

/-- **Regret bound for the cyclic expert policy.**
For $n>0$ labelled actions, at zero-based time $t$ choose action $t\bmod n$, regardless of
previous observations. For any horizon $T$ and any full loss vectors with entries in $[0,1]$,
the total loss of this policy minus the least total loss of one fixed action is at most
$T-\lfloor T/n\rfloor$.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.3, p. 10 of the author-hosted chapter,
states the adversarial lower bound for deterministic expert choice. The matching upper
bound for the cyclic policy on arbitrary unit-interval losses is proved here. -/
theorem cyclic_regret_le {n : ℕ} [NeZero n] (l : ℕ → Fin n → Set.Icc (0 : ℝ) 1) (T : ℕ) :
    let cycle := ofDeterministic (X := Fin n) (fun t _ => ⟨t % n, Nat.mod_lt _ (NeZero.pos n)⟩)
    externalRegret (fun (t : Fin T) x => (decision cycle l t.val).weights x)
      (fun t x => (l t.val x : ℝ)) ≤ (T : ℝ) - ((T / n : ℕ) : ℝ) := by
  dsimp only; rw [externalRegret_decisions]; obtain ⟨i, hi⟩ := leaders_nonempty l T
  change cumulativeLoss (fun (t : Fin T) x => (l t.val x : ℝ)) i = bestLoss l T at hi
  rw [← hi]; simp only [decision, ofDeterministic, Convexity.StdSimplex.single,
    Finsupp.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  unfold cumulativeLoss; linarith [cyclic_upper l T i]

end Cslib.MachineLearning.OnlineExperts
