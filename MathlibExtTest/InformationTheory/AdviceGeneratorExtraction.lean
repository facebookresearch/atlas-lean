/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdviceGeneratorExtraction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Nonuniform truth-table weights with two advice choices

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Theorem 7.73, pp. 267–268; the weighted source, four-seed baseline, and exact saturation below are finite diagnostics devised here, not the book's generator.
-/

open InformationTheory.AdviceExtraction Finset

private abbrev F := Fin 2 → Bool
private def peak : F := fun _ ↦ true
private noncomputable def p (f : F) : ℝ := 1 / 6 + if f = peak then 1 / 3 else 0

private lemma subtotal (S : Finset F) :
    ∑ f ∈ S, p f = S.card / 6 + if peak ∈ S then 1 / 3 else 0 := by
  simp [p, sum_add_distrib, nsmul_eq_mul, div_eq_mul_inv]

-- The four source masses are 1/2,1/6,1/6,1/6. Charging both advice strings at the
-- maximal atom would give one instead of the attained 2/3.
private lemma packed : heavy p 2 = 2 / 3 := by
  obtain ⟨hm, S, hS, he⟩ := heavy_spec p 2
  apply le_antisymm
  · rw [he, subtotal]; have h : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS
    split_ifs <;> linarith
  · let U : Finset F := {peak, fun _ ↦ false}
    have hU : U.card = 2 := by decide
    have H := hm U hU.le; rw [subtotal, hU, ite_eq_left (show peak ∈ U by decide)] at H
    norm_num at H ⊢; exact H

private def baseline (j : Fin 4) : Fin 2 := if j = 0 then 1 else 0

-- This baseline has a 1/4 excess on {0}, exactly the threshold. A generator with two
-- advice indices can therefore have error exactly 1/4+(1/2−1/4)·2/3 = 5/12.
example : ∃ (G : F → Fin 4 → Fin 2) (read : Fin 2 → F),
    Reconstructs G (1 / 4) (fun _ ↦ univ) (fun _ z i ↦ if read z i then 1 else 0) ∧
    error (output G p) = 5 / 12 := by
  have hn (f : F) : 0 ≤ p f := by unfold p; split_ifs <;> norm_num
  have ht : ∑ f, p f = 1 := by rw [subtotal]; norm_num
  have base (T : Finset (Fin 2)) : rate baseline T ≤ (T.card : ℝ) / 2 + 1 / 4 := by
    have hc : ∀ T : Finset (Fin 2), (univ.filter fun j ↦ baseline j ∈ T).card ≤ 2 * T.card + 1 :=
      by decide
    have H : ((univ.filter fun j ↦ baseline j ∈ T).card : ℝ) ≤ 2 * T.card + 1 := by
      exact_mod_cast hc T
    unfold rate; norm_num; linarith
  have hs : rate baseline {0} = 1 / (2 : ℝ) + 1 / 4 := by
    rw [rate, show (univ.filter fun j ↦ baseline j ∈ ({0} : Finset (Fin 2))).card = 3 by decide]
    norm_num
  obtain ⟨G, read, hr, he⟩ := sharp 2 (by norm_num : (0 : ℝ) ≤ 1 / 4) p hn ht baseline 0 base hs
  refine ⟨G, read, hr, ?_⟩; rw [he, packed]; norm_num

-- At success exactly one half, the same advice marginal serves two opposite tables.
example : ∃ f g : F, f ≠ g ∧ ∀ i, ∀ b ∈ ({f i, g i} : Finset Bool),
    (1 / 2 : ℝ) ≤ (if b then 1 / 2 else 1 - 1 / 2) := by
  refine ⟨peak, fun _ ↦ false, by decide, fun _ b _ ↦ ?_⟩; cases b <;> norm_num
