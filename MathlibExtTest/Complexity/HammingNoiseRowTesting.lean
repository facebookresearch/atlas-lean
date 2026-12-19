/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingNoiseRowTesting
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open scoped symmDiff

example (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (A : Finset (Finset (Fin n))) :
    let w := fun k : ℕ => p^k*(1-p)^(n-k)
    (∑ z ∈ A, (w ((∅ : Finset (Fin n)) ∆ z).card - w ((univ : Finset (Fin n)) ∆ z).card)) ≤
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (if k < n-k then w k - w (n-k) else 0) := by
  have h := hamming_noise_row_testing n p hp
  exact ((h.2.1 ∅ univ).2 ⟨A,rfl⟩).trans_eq h.2.2

/-- For `n = 3` and inputs `{0}` and `{0, 1, 2}`, the outcomes strictly nearer to `{0}` are `∅`
and `{0}`. -/
example : (univ.filter fun z : Finset (Fin 3) =>
    (({0} : Finset (Fin 3)) ∆ z).card < ((univ : Finset (Fin 3)) ∆ z).card) = {∅, {0}} := by
  decide

/-- With `p = 1/4` the event `{∅, {0}}` has gain `1/2`, no event has a larger gain, and adding
the tied outcome `{0, 1}` leaves the gain unchanged. -/
example :
    let w := fun k : ℕ => (1 / 4 : ℝ) ^ k * (1 - 1 / 4) ^ (3 - k)
    let gain := fun A : Finset (Finset (Fin 3)) =>
      ∑ z ∈ A, (w (({0} : Finset (Fin 3)) ∆ z).card - w ((univ : Finset (Fin 3)) ∆ z).card)
    gain {∅, {0}} = 1 / 2 ∧ gain {∅, {0}, {0, 1}} = 1 / 2 ∧ ∀ A, gain A ≤ 1 / 2 := by
  intro w gain
  have B : (univ.filter fun z : Finset (Fin 3) =>
      (({0} : Finset (Fin 3)) ∆ z).card < ((univ : Finset (Fin 3)) ∆ z).card) = {∅, {0}} := by
    decide
  have c1 : (({0} : Finset (Fin 3)) ∆ ∅).card = 1 := by decide
  have c2 : ((univ : Finset (Fin 3)) ∆ ∅).card = 3 := by decide
  have c3 : (({0} : Finset (Fin 3)) ∆ {0}).card = 0 := by decide
  have c4 : ((univ : Finset (Fin 3)) ∆ {0}).card = 2 := by decide
  have c5 : (({0} : Finset (Fin 3)) ∆ {0, 1}).card = 1 := by decide
  have c6 : ((univ : Finset (Fin 3)) ∆ {0, 1}).card = 1 := by decide
  have g2 : gain {∅, {0}} = 1 / 2 := by
    simp only [gain, w]; rw [sum_pair (by decide), c1, c2, c3, c4]; norm_num
  refine ⟨g2, ?_, fun A => ?_⟩
  · simp only [gain, w]
    rw [sum_insert (by decide), sum_pair (by decide), c1, c2, c3, c4, c5, c6]; norm_num
  · have h := (hamming_noise_row_testing 3 (1 / 4) ⟨by norm_num, by norm_num⟩).2.1 {0} univ
    have le := h.2 ⟨A, rfl⟩
    simp only [B] at le
    exact le.trans_eq g2

/-- Equal inputs: no outcome is strictly nearer to one of them, and no event has positive gain. -/
example (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : Finset (Fin n))
    (A : Finset (Finset (Fin n))) :
    (univ.filter fun z : Finset (Fin n) => (x ∆ z).card < (x ∆ z).card) = ∅ ∧
    (∑ z ∈ A, (p ^ (x ∆ z).card * (1 - p) ^ (n - (x ∆ z).card) -
      p ^ (x ∆ z).card * (1 - p) ^ (n - (x ∆ z).card))) ≤ 0 := by
  have empty : (univ.filter fun z : Finset (Fin n) => (x ∆ z).card < (x ∆ z).card) = ∅ := by
    simp
  refine ⟨empty, ?_⟩
  have le := ((hamming_noise_row_testing n p hp).2.1 x x).2 ⟨A, rfl⟩
  simp only [empty, sum_empty] at le
  exact le
