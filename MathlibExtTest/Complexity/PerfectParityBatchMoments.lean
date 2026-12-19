/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PerfectParityBatchMoments
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F, S.Nonempty) :
    (𝔼 z : Fin m → BoolCube n, if 0 < (F.filter fun S => ∀ j, cubeChi n S (z j) = 1).card
      then (1 : ℝ) else 0) ≤ F.card * (1/2 : ℝ)^m :=
  (perfect_parity_batch_moments m F hF).2.2.1

-- Helpers for exact counts: parity signs as parities of the number of `false` coordinates.
private lemma chi_eq_one {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x = 1 ↔ (S.filter fun i => x i = false).card % 2 = 0 := by
  have h : cubeChi n S x = (-1 : ℝ) ^ (S.filter fun i => x i = false).card := by
    unfold cubeChi
    rw [← prod_filter_mul_prod_filter_not S (fun i => x i = false)]
    rw [prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]; rfl : ∀ i ∈ S.filter (fun i => x i = false), cubeVal (x i) = -1)]
    rw [prod_congr rfl (fun i hi => by simp only [mem_filter, Bool.not_eq_false] at hi; rw [hi.2]; rfl : ∀ i ∈ S.filter (fun i => ¬ x i = false), cubeVal (x i) = 1)]
    simp
  rw [h, neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]

private lemma chi_eq_neg_one {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x = -1 ↔ ¬ (S.filter fun i => x i = false).card % 2 = 0 := by
  rw [← chi_eq_one]
  rcases cubeChi_eq_one_or_neg_one S x with h | h <;> rw [h] <;> norm_num

private lemma ind {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (q : α → Prop)
    [DecidablePred q] (h : ∀ z, p z ↔ q z) :
    (𝔼 z, if p z then (1 : ℝ) else 0) = ((univ.filter q).card : ℝ) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_boole]; simp_rw [h]

private abbrev F3 : Finset (Finset (Fin 2)) := {{0},{1},{0,1}}

-- All three nonzero frequencies in dimension two, one draw: some parity is `+1` at every
-- input, so `Pr(X>0) = 1`.
example : (𝔼 z : Fin 1 → BoolCube 2,
    if 0 < (F3.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card then (1 : ℝ) else 0) = 1 := by
  rw [ind _ (fun z : Fin 1 → BoolCube 2 =>
    0 < (F3.filter fun S => ∀ j, (S.filter fun i => z j i = false).card % 2 = 0).card)
    (fun z => by simp_rw [chi_eq_one])]
  rw [show (univ.filter fun z : Fin 1 → BoolCube 2 =>
    0 < (F3.filter fun S => ∀ j, (S.filter fun i => z j i = false).card % 2 = 0).card).card = 4
    by decide]
  norm_num

-- With the opposite sign, only the all-true input has no parity equal to `-1`: probability `3/4`.
example : (𝔼 z : Fin 1 → BoolCube 2,
    if 0 < (F3.filter fun S => ∀ j, cubeChi 2 S (z j) = -1).card then (1 : ℝ) else 0) = 3/4 := by
  rw [ind _ (fun z : Fin 1 → BoolCube 2 =>
    0 < (F3.filter fun S => ∀ j, ¬ (S.filter fun i => z j i = false).card % 2 = 0).card)
    (fun z => by simp_rw [chi_eq_neg_one])]
  rw [show (univ.filter fun z : Fin 1 → BoolCube 2 =>
    0 < (F3.filter fun S => ∀ j, ¬ (S.filter fun i => z j i = false).card % 2 = 0).card).card = 3
    by decide]
  norm_num

private abbrev F2 : Finset (Finset (Fin 2)) := {{0},{1}}

-- Two distinct nonzero frequencies, `n = m = 2`: `E[X] = 1/2` and `E[X²] = 5/8`.
example : (𝔼 z : Fin 2 → BoolCube 2, ((F2.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card : ℝ))
      = 1/2 ∧
    (𝔼 z : Fin 2 → BoolCube 2, ((F2.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card : ℝ)^2)
      = 5/8 := by
  obtain ⟨h1, h2, -, -⟩ := perfect_parity_batch_moments 2 F2 (by decide)
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> norm_num

-- Same family: `Pr(X>0) = 7/16`, and the theorem's second-moment lower bound applies.
example : (𝔼 z : Fin 2 → BoolCube 2,
    if 0 < (F2.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card then (1 : ℝ) else 0) = 7/16 := by
  rw [ind _ (fun z : Fin 2 → BoolCube 2 =>
    0 < (F2.filter fun S => ∀ j, (S.filter fun i => z j i = false).card % 2 = 0).card)
    (fun z => by simp_rw [chi_eq_one])]
  rw [show (univ.filter fun z : Fin 2 → BoolCube 2 =>
    0 < (F2.filter fun S => ∀ j, (S.filter fun i => z j i = false).card % 2 = 0).card).card = 7
    by decide]
  norm_num

example : (1/2 : ℝ)^2 ≤ (𝔼 z : Fin 2 → BoolCube 2,
    if 0 < (F2.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card then (1 : ℝ) else 0) * (5/8) := by
  obtain ⟨-, -, -, h⟩ := perfect_parity_batch_moments 2 F2 (by decide)
  norm_num at h ⊢; linarith

-- Empty family: the count is zero, so both moments vanish and so does the probability bound.
example (n m : ℕ) :
    (𝔼 z : Fin m → BoolCube n, (((∅ : Finset (Finset (Fin n))).filter
      fun S => ∀ j, cubeChi n S (z j) = 1).card : ℝ)) = 0 ∧
    (𝔼 z : Fin m → BoolCube n, if 0 < ((∅ : Finset (Finset (Fin n))).filter
      fun S => ∀ j, cubeChi n S (z j) = 1).card then (1 : ℝ) else 0) ≤ 0 := by
  obtain ⟨h1, -, h3, -⟩ := perfect_parity_batch_moments m (∅ : Finset (Finset (Fin n))) (by simp)
  exact ⟨h1.trans (by simp), h3.trans (by simp)⟩

-- Zero-length batch with three frequencies: every parity is vacuously positive, `X = L = 3`.
example : (𝔼 z : Fin 0 → BoolCube 2, ((F3.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card : ℝ))
      = 3 ∧
    (𝔼 z : Fin 0 → BoolCube 2, ((F3.filter fun S => ∀ j, cubeChi 2 S (z j) = 1).card : ℝ)^2)
      = 9 := by
  obtain ⟨h1, h2, -, -⟩ := perfect_parity_batch_moments 0 F3 (by decide)
  have hc : F3.card = 3 := by decide
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> norm_num [hc]
