/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RandomGraphDiameterTwo
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! # Exact probabilities among the 64 labeled graphs on four vertices -/

open MeasureTheory Finset unitInterval Filter
open MathlibExt.Combinatorics.RamseyErdosLowerBound
  MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphDiameterTwo
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped Topology

namespace MathlibExtTest.RandomGraphDiameterTwo

private abbrev Ω := Pair 4 → Bool
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable abbrev μ := randomSubsetLaw (fun _ : Pair 4 ↦ half)
private def e : Pair 4 := ⟨{0, 1}, by decide⟩
private def f : Pair 4 := ⟨{0, 2}, by decide⟩
private def g : Pair 4 := ⟨{2, 3}, by decide⟩
private def edge (w : Ω) (i j : Fin 4) : Bool :=
  if h : i ≠ j then w ⟨{i, j}, card_pair h⟩ else false
private def far (s : Pair 4) (w : Ω) : Bool :=
  decide (w s = false ∧ ¬ ∃ i : Fin 4, ∀ j ∈ s.val, edge w i j = true)
private lemma edge_iff (w : Ω) (i j : Fin 4) : edge w i j = true ↔ (pairGraph w).Adj i j := by
  unfold edge; split_ifs with h
  · exact ⟨fun on ↦ ⟨h, on⟩, fun ⟨_, on⟩ ↦ on⟩
  · exact ⟨by simp, fun adj ↦ (h adj.ne).elim⟩
private lemma far_iff (s : Pair 4) (w : Ω) : far s w = true ↔ w ∈ farPair s := by
  simp [far, farPair, edge_iff]
private lemma atom (w : Ω) : μ.real {w} = 1 / 64 := by
  rw [randomSubsetLaw_real_singleton]
  have eq (i : Pair 4) : (if w i then (half : ℝ) else 1 - (half : ℝ)) = 1 / 2 := by
    cases w i <;> norm_num [half]
  rw [prod_congr rfl (fun i _ ↦ eq i), prod_const, card_univ, Fintype.card_finset_len,
    Fintype.card_fin, show Nat.choose 4 2 = 6 by decide]; norm_num
private lemma counting (b : Ω → Bool) :
    μ.real {w | b w = true} = ((univ.filter fun w ↦ b w).card : ℝ) / 64 := by
  rw [show {w | b w = true} = (↑(univ.filter fun w ↦ b w = true) : Set Ω) by ext; simp,
    ← sum_measureReal_singleton]
  simp_rw [atom]; rw [sum_const, nsmul_eq_mul]; ring

private def edges : Fin 6 → Pair 4 :=
  ![e, f, ⟨{0, 3}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, g]
private def bit (s : Pair 4) : ℕ :=
  if s = edges 0 then 0 else if s = edges 1 then 1 else if s = edges 2 then 2 else
  if s = edges 3 then 3 else if s = edges 4 then 4 else 5
private def graph (i : Fin 64) (s : Pair 4) : Bool := i.val.testBit (bit s)
private lemma bij : Function.Bijective graph := by
  apply (Fintype.bijective_iff_injective_and_card graph).mpr; constructor
  · intro a b h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 6
    · have decoder : ∀ j : Fin 6, bit (edges j) = j.val := by decide +kernel
      have he := congrFun h (edges ⟨k, hk⟩); simpa only [graph, decoder] using he
    · have pow : 64 ≤ 2 ^ k := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ k by omega)
      rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le pow),
        Nat.testBit_eq_false_of_lt (b.isLt.trans_le pow)]
  · simp [Fintype.card_finset_len, show Nat.choose 4 2 = 6 by decide]
private lemma mask_count (b : Ω → Bool) : μ.real {w | b w = true} =
    ((univ.filter fun i : Fin 64 ↦ b (graph i)).card : ℝ) / 64 := by
  rw [counting]; congr 2
  apply card_bij' (fun w _ ↦ (Equiv.ofBijective graph bij).symm w) (fun i _ ↦ graph i)
  · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
    change b ((Equiv.ofBijective graph bij) ((Equiv.ofBijective graph bij).symm w)) = true
    simpa using hw
  · intro i hi; simpa using hi
  · intro w _; exact (Equiv.ofBijective graph bij).apply_symm_apply w
  · intro i _; exact (Equiv.ofBijective graph bij).symm_apply_apply i

-- A pair fails in 18 graphs. Even two disjoint vertex pairs are not independent:
-- seven graphs realize both obstructions, versus ten for pairs with a shared endpoint.
example : μ.real (farPair e) = 9 / 32 ∧ μ.real (farPair e ∩ farPair f) = 5 / 32 ∧
    μ.real (farPair e ∩ farPair g) = 7 / 64 := by
  have mass (s : Pair 4) : μ.real (farPair e ∩ farPair s) =
      ((univ.filter fun i : Fin 64 ↦ far e (graph i) && far s (graph i)).card : ℝ) / 64 := by
    rw [← mask_count (fun w ↦ far e w && far s w)]; congr 1; ext w; simp [far_iff]
  have one := farPair_mass half e
  have h : (univ.filter fun i : Fin 64 ↦ far e (graph i) && far f (graph i)).card = 10 := by
    decide +kernel
  have k : (univ.filter fun i : Fin 64 ↦ far e (graph i) && far g (graph i)).card = 7 := by
    decide +kernel
  rw [mass, mass, h, k]; norm_num [half] at one ⊢; exact one

-- Test the event itself, not just the union bound: 26 of the 64 graphs have diameter
-- at most two; twelve of the other connected graphs are paths of length three.
example : μ.real {w | (pairGraph w).ediam ≤ 2} = 13 / 32 := by
  let ok (w : Ω) := decide (∀ j : Fin 6, far (edges j) w = false)
  have onto : Function.Surjective edges := by
    have bij' := (Fintype.bijective_iff_injective_and_card edges).mpr
    apply (bij' ⟨?_, by simp [Fintype.card_finset_len, show Nat.choose 4 2 = 6 by decide]⟩).2
    intro a b eq; apply Fin.ext
    simpa only [show ∀ j : Fin 6, bit (edges j) = j.val by decide +kernel]
      using congrArg bit eq
  have code : {w : Ω | (pairGraph w).ediam ≤ 2} = {w | ok w = true} := by
    ext w; simp only [Set.mem_ofPred_eq, ediam_le_two_iff, ok, decide_eq_true_eq]
    constructor
    · intro h j; simpa only [← far_iff, Bool.not_eq_true] using h (edges j)
    · intro h s; obtain ⟨j, rfl⟩ := onto s; simpa only [← far_iff, Bool.not_eq_true] using h j
  rw [code, mask_count,
    show (univ.filter fun i : Fin 64 ↦ ok (graph i)).card = 26 by decide +kernel]
  norm_num

example : (∫ w, count (farPair (n := 4)) w ∂μ) = 27 / 16 := by
  rw [mean_farPair_count, show Nat.choose 4 2 = 6 by decide]; norm_num [half]

end MathlibExtTest.RandomGraphDiameterTwo
