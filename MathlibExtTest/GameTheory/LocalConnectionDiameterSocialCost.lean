/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionDiameterSocialCost
import Mathlib.Tactic

/-! # A cyclic equilibrium with a strictly cheaper comparison profile

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.3, Lemma 19.4, pp. 489–490, for the cost comparison problem. The four-cycle equilibrium and its numerical costs, the disconnected comparison, and the singleton check are proved here.
-/

open MathlibExt.GameTheory.LocalConnection Finset SimpleGraph
open scoped ENNReal NNReal

private abbrev P := Fin 4
private def cycle : Profile P := fun u => univ.filter (fun v => v.val = u + 1)
private def clique : Profile P := fun u => univ.filter (fun v => u < v.val)

private instance (s : Profile P) (u v : P) : Decidable (buys s u v) := by
  unfold buys
  by_cases h : v ≠ u
  · exact decidable_of_iff (⟨v, h⟩ ∈ s u) ⟨fun p => ⟨h, p⟩, fun ⟨_, p⟩ => p⟩
  · exact isFalse fun ⟨ne, _⟩ => h ne

private instance (s : Profile P) : DecidableRel (network s).Adj :=
  fun x y => inferInstanceAs (Decidable (buys s x y ∨ buys s y x))

-- A deviation pays one per purchase and has distance at least two to each nonneighbor.
-- This lower bill is computable even if the deviation disconnects its buyer.
private def toll (s : Profile P) (x y : P) :=
  if x = y then 0 else if (network s).Adj x y then 1 else 2
private def bill (s : Profile P) (x : P) := (s x).card + ∑ y, toll s x y

private lemma bill_le (s : Profile P) (u : P) : (bill s u : ℝ≥0∞) ≤ playerCost 1 s u := by
  simp only [bill, playerCost, distanceCost, ENNReal.coe_one, one_mul, Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right; apply sum_le_sum; intro v _
  rw [ENat.natCast_le_toENNReal]
  by_cases e : u = v
  · simp [toll, e]
  have h0 : (network s).edist u v ≠ 0 := edist_eq_zero_iff.not.mpr e
  by_cases h : (network s).Adj u v
  · rw [toll, ite_eq_right e, ite_eq_left h, edist_eq_one_iff_adj.mpr h]; rfl
  have h1 : (network s).edist u v ≠ 1 := edist_eq_one_iff_adj.not.mpr h
  simp only [toll, ite_eq_right e, ite_eq_right h, Nat.cast_ofNat]
  generalize (network s).edist u v = z at *
  induction z using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have h0' : n ≠ 0 := by exact_mod_cast h0
    have h1' : n ≠ 1 := by exact_mod_cast h1
    exact_mod_cast (show 2 ≤ n by omega)

private def TwoSteps (s : Profile P) := ∀ u v : P, u = v ∨ (network s).Adj u v ∨
  ∃ z, (network s).Adj u z ∧ (network s).Adj v z

private lemma bill_exact (s : Profile P) (h : TwoSteps s) (u : P) :
    playerCost 1 s u = (bill s u : ℝ≥0∞) := by
  simp only [playerCost, distanceCost, ENNReal.coe_one, one_mul, bill, Nat.cast_add, Nat.cast_sum]
  congr 1; apply sum_congr rfl; intro v _
  by_cases eq : u = v
  · simp [eq, toll]
  by_cases adj : (network s).Adj u v
  · rw [toll, ite_eq_right eq, ite_eq_left adj, edist_eq_one_iff_adj.mpr adj]; simp
  have dist := edist_eq_two_iff.mpr ⟨eq, adj, ((h u v).resolve_left eq).resolve_left adj⟩
  rw [toll, ite_eq_right eq, ite_eq_right adj, dist]; simp

private lemma cycle_nash (u : P) (b : Strategy P u) :
    playerCost 1 cycle u ≤ playerCost 1 (Function.update cycle u b) u := by
  have h := (by decide : ∀ x : P, ∀ b : Strategy P x,
    bill cycle x ≤ bill (Function.update cycle x b) x) u b
  rw [bill_exact cycle (by unfold TwoSteps; decide)]
  exact (Nat.cast_le.mpr h).trans (bill_le _ _)

-- The cyclic profile buys four edges and has sixteen units of ordered distance cost.
-- Completing the graph buys six edges but reduces that distance sum to twelve.
example : socialCost 1 cycle = 20 ∧ socialCost 1 clique = 18 ∧
    ∀ t : Profile P, socialCost 1 cycle ≤ 3 * ((network cycle).diam : ℝ≥0∞) * socialCost 1 t := by
  have exactCost (s : Profile P) (hs : TwoSteps s) :
      socialCost 1 s = ((∑ x, bill s x : ℕ) : ℝ≥0∞) := by
    simp only [socialCost, Nat.cast_sum, bill_exact s hs]
  refine ⟨?_, ?_, equilibrium_socialCost_le_three_diam 1 cycle cycle_nash⟩
  · rw [exactCost _ (by unfold TwoSteps; decide), show ∑ x, bill cycle x = 20 by decide]; rfl
  · rw [exactCost _ (by unfold TwoSteps; decide), show ∑ x, bill clique x = 18 by decide]; rfl

-- On four players the profile with no purchases is disconnected, so even at price zero
-- it is an infinite-cost comparator. The unreachable ordered pair (0,1) already suffices.
example : socialCost 0 (fun _ : P => ∅) = ⊤ := by
  let z : Profile P := fun _ => ∅
  have gb : network z = ⊥ := by
    ext a b; simp [network_adj_iff, buys, z]
  have h : distanceCost (network z) 0 = ⊤ := by
    apply ENNReal.sum_eq_top.mpr
    refine ⟨1, mem_univ _, ?_⟩
    rw [gb, edist_bot_of_ne (by decide : (0 : P) ≠ 1), ENat.toENNReal_top]
  change socialCost 0 z = ⊤
  apply ENNReal.sum_eq_top.mpr
  exact ⟨0, mem_univ _, by simp [playerCost, h]⟩

-- A lone player pays nothing regardless of the price, even though the factor 3d vanishes.
example (α : ℝ≥0) (s : Profile Unit) : socialCost α s = 0 := by
  have zero : ∀ u, s u = ∅ := fun u =>
    eq_empty_iff_forall_notMem.mpr fun w _ => w.2 (Subsingleton.elim ..)
  simp [socialCost, playerCost, distanceCost, zero]
