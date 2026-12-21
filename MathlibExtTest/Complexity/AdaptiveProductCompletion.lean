/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdaptiveProductCompletion
import Mathlib.Tactic

open MathlibExt.Complexity Finset
open scoped BigOperators

-- A decision tree on two bits: query bit 0, stop on `true`, otherwise query bit 1.
-- Bit 0 is `true` with probability 2/3 and bit 1 with probability 3/4.
private noncomputable def p : Fin 2 → Bool → ℝ :=
  fun i b => if i = 0 then (if b then 2 / 3 else 1 / 3) else (if b then 3 / 4 else 1 / 4)

private def seen : Fin 3 → Finset (Fin 2) := ![{0}, {0, 1}, {0, 1}]

private def answer : Fin 3 → Fin 2 → Bool := ![fun _ => true, ![false, true], ![false, false]]

private lemma p_nn (i : Fin 2) (b : Bool) : 0 ≤ p i b := by
  fin_cases i <;> cases b <;> norm_num [p]

private lemma p_total (i : Fin 2) : ∑ b, p i b = 1 := by
  fin_cases i <;> norm_num [p, Fintype.sum_bool]

-- Each word reaches exactly one leaf.
private lemma part (x : Fin 2 → Bool) : ∃! l, ∀ i ∈ seen l, x i = answer l i := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;>
    first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

-- The three leaf masses.
example : (∑ x ∈ (univ : Finset (Fin 2 → Bool)) with ∀ i ∈ seen 0, x i = answer 0 i,
    ∏ i, p i (x i)) = 2 / 3 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  convert tree.2.1 0 using 1 <;> norm_num [seen, answer, p]

example : (∑ x ∈ (univ : Finset (Fin 2 → Bool)) with ∀ i ∈ seen 1, x i = answer 1 i,
    ∏ i, p i (x i)) = 1 / 4 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  convert tree.2.1 1 using 1 <;> norm_num [seen, answer, p]

example : (∑ x ∈ (univ : Finset (Fin 2 → Bool)) with ∀ i ∈ seen 2, x i = answer 2 i,
    ∏ i, p i (x i)) = 1 / 12 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  convert tree.2.1 2 using 1 <;> norm_num [seen, answer, p]

-- Given the early-stop leaf (mass 2/3), the compatible word `(true, true)` has conditional
-- probability 3/4 and the incompatible word `(false, true)` has conditional probability zero.
example : (if ∀ i ∈ seen 0, ![true, true] i = answer 0 i then
    ∏ i, p i (![true, true] i) else 0) / (2 / 3) = 3 / 4 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  have m : (∏ i ∈ seen 0, p i (answer 0 i)) = 2 / 3 := by simp [seen, answer, p]
  have h := tree.2.2.2.2.1 0 (by rw [m]; norm_num) ![true, true]
  have c : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  simp only [m] at h
  convert h using 1 <;> simp [seen, answer, c, p]

example : (if ∀ i ∈ seen 0, ![false, true] i = answer 0 i then
    ∏ i, p i (![false, true] i) else 0) / (2 / 3) = 0 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  have m : (∏ i ∈ seen 0, p i (answer 0 i)) = 2 / 3 := by simp [seen, answer, p]
  have h := tree.2.2.2.2.1 0 (by rw [m]; norm_num) ![false, true]
  simp only [m] at h
  convert h using 1 <;> simp [seen, answer]

-- A fresh query of bit 1 at the early-stop leaf: the joint mass with bit 1 `true` is 1/2.
example : (∑ x ∈ (univ : Finset (Fin 2 → Bool)) with
    (∀ i ∈ seen 0, x i = answer 0 i) ∧ x 1 = true, ∏ i, p i (x i)) = 1 / 2 := by
  have tree := adaptive_product_completion p p_nn p_total seen answer part
  dsimp only at tree
  convert tree.2.2.2.2.2 0 1 (by decide) true using 1 <;> norm_num [seen, answer, p]

-- A zero-mass leaf: one bit that is always `true`, with a leaf for each answer. The leaf
-- recording `false` has mass zero, and recombination still gives the word law.
private def q : Fin 1 → Bool → ℝ := fun _ b => if b then 1 else 0

example : (∏ i ∈ ({0} : Finset (Fin 1)), q i false) = 0 := by simp [q]

example (x : Fin 1 → Bool) : (∑ l : Bool, (∏ i ∈ ({0} : Finset (Fin 1)), q i l) *
    (if ∀ i ∈ ({0} : Finset (Fin 1)), x i = l then
      ∏ i ∈ ({0} : Finset (Fin 1))ᶜ, q i (x i) else 0)) = ∏ i, q i (x i) := by
  have h := adaptive_product_completion q (by intro _ b; cases b <;> simp [q])
    (by intro; simp [q]) (fun _ : Bool => {0}) (fun l _ => l)
    (by intro x; exact ⟨x 0, by simp, fun l hl => by simpa using (hl 0 (by simp)).symm⟩)
  dsimp only at h
  convert h.2.2.2.1 x
