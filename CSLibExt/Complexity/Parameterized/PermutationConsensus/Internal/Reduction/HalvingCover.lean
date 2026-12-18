/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A halving cover for compressions of tuples

If tuples of `T` elements of a finite set `V` are mapped by `F` into a set `Y` with at most `2^T`
elements, then some value `y` of `F` covers at least half of `V`: at least half of the elements
of `V` occur in some tuple mapped to `y`. Repeating, `Nat.size |V|` values cover all of `V`.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.HalvingCover

open Finset

variable {α β : Type*}

open scoped Classical in
/-- The elements of `V` that occur in a tuple over `V` mapped to `y`. -/
noncomputable def cov (V : Finset α) (T : ℕ) (F : (Fin T → α) → β) (y : β) : Finset α :=
  V.filter fun v => ∃ S : Fin T → α, (∀ i, S i ∈ V) ∧ F S = y ∧ ∃ i, S i = v

lemma exists_half_cover (V : Finset α) (T : ℕ) (hT : 1 ≤ T) (Y : Finset β) (F : (Fin T → α) → β)
    (hF : ∀ S : Fin T → α, (∀ i, S i ∈ V) → F S ∈ Y) (hY : Y.card ≤ 2 ^ T) (hV : V.Nonempty) :
    ∃ y ∈ Y, V.card ≤ 2 * (cov V T F y).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hVpos : 0 < V.card := Finset.card_pos.mpr hV
  have hVT : 0 < V.card ^ T := pow_pos hVpos T
  -- all tuples
  have hsub : Fintype.piFinset (fun _ : Fin T => V) ⊆
      Y.biUnion fun y => Fintype.piFinset (fun _ : Fin T => cov V T F y) := by
    intro S hS
    rw [Fintype.mem_piFinset] at hS
    rw [Finset.mem_biUnion]
    refine ⟨F S, hF S hS, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [cov, Finset.mem_filter]
    exact ⟨hS i, S, hS, rfl, i, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset_const] at hcard
  have hunion := Finset.card_biUnion_le (s := Y)
    (t := fun y => Fintype.piFinset (fun _ : Fin T => cov V T F y))
  have hY0 : Y.Nonempty := by
    obtain ⟨v, hv⟩ := hV
    exact ⟨F (fun _ => v), hF _ (fun _ => hv)⟩
  have hlt : ∀ y ∈ Y, 2 ^ T * (cov V T F y).card ^ T < V.card ^ T := by
    intro y hy
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (hcon y hy) (by omega)
  have h1 : V.card ^ T ≤ ∑ y ∈ Y, (cov V T F y).card ^ T := by
    refine hcard.trans (hunion.trans (Finset.sum_le_sum fun y _ => ?_))
    rw [Fintype.card_piFinset_const]
  have h2 : ∑ y ∈ Y, 2 ^ T * (cov V T F y).card ^ T < ∑ y ∈ Y, V.card ^ T :=
    Finset.sum_lt_sum_of_nonempty hY0 hlt
  have h3 : 2 ^ T * V.card ^ T ≤ 2 ^ T * ∑ y ∈ Y, (cov V T F y).card ^ T :=
    Nat.mul_le_mul_left _ h1
  have h4 : 2 ^ T * ∑ y ∈ Y, (cov V T F y).card ^ T =
      ∑ y ∈ Y, 2 ^ T * (cov V T F y).card ^ T := by rw [Finset.mul_sum]
  have h5 : ∑ y ∈ Y, V.card ^ T = Y.card * V.card ^ T := by simp
  have h6 : Y.card * V.card ^ T ≤ 2 ^ T * V.card ^ T := Nat.mul_le_mul_right _ hY
  linarith

/-- **A small cover.** The elements of `V` are covered by `Nat.size |V|` values of `F`, each the
image of a tuple over `V`, such that every element of `V` occurs in a tuple mapped to one of
them. -/
theorem exists_small_cover (T : ℕ) (hT : 1 ≤ T) (Y : Finset β) (F : (Fin T → α) → β)
    (hY : Y.card ≤ 2 ^ T) :
    ∀ V : Finset α, (∀ S : Fin T → α, (∀ i, S i ∈ V) → F S ∈ Y) →
      ∃ Ys : Finset β, Ys ⊆ Y ∧ Ys.card ≤ Nat.size V.card ∧
        (∀ y ∈ Ys, ∃ S : Fin T → α, (∀ i, S i ∈ V) ∧ F S = y) ∧
        ∀ v ∈ V, ∃ y ∈ Ys, ∃ S : Fin T → α, (∀ i, S i ∈ V) ∧ F S = y ∧ ∃ i, S i = v := by
  classical
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hF
    by_cases hV : V.Nonempty
    · obtain ⟨y, hy, hhalf⟩ := exists_half_cover V T hT Y F hF hY hV
      set C := cov V T F y with hC
      have hCV : C ⊆ V := Finset.filter_subset _ _
      set V' := V \ C with hV'
      have hVpos : 0 < V.card := Finset.card_pos.mpr hV
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hV'V : V' ⊂ V := Finset.sdiff_ssubset hCV hCne
      have hF' : ∀ S : Fin T → α, (∀ i, S i ∈ V') → F S ∈ Y := fun S hS =>
        hF S fun i => (Finset.mem_sdiff.mp (hS i)).1
      obtain ⟨Ys', hYs'Y, hYs'c, hYs'S, hYs'cov⟩ := ih V' hV'V hF'
      have hcardV' : 2 * V'.card ≤ V.card := by
        have : V'.card = V.card - C.card := Finset.card_sdiff_of_subset hCV
        omega
      have hsz : Nat.size V'.card + 1 ≤ Nat.size V.card := by
        by_cases h0 : V'.card = 0
        · have := Nat.size_pos.mpr hVpos
          rw [h0, Nat.size_zero]; omega
        · have h1 : 2 ^ (Nat.size V'.card - 1) ≤ V'.card := by
            have := Nat.lt_size.mp (show Nat.size V'.card - 1 < Nat.size V'.card by
              have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0); omega)
            exact this
          have h2 : 2 ^ (Nat.size V'.card) ≤ V.card := by
            have : 2 ^ (Nat.size V'.card) = 2 * 2 ^ (Nat.size V'.card - 1) := by
              have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0)
              rw [← pow_succ']; congr 1; omega
            omega
          exact Nat.lt_size.mpr h2
      refine ⟨insert y Ys', ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hy hYs'Y
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro y' hy'
        rcases Finset.mem_insert.mp hy' with rfl | h
        · -- a witness tuple over `V`
          obtain ⟨v, hv⟩ := hCne
          simp only [hC, cov, Finset.mem_filter] at hv
          obtain ⟨_, S, hS, hFS, _⟩ := hv
          exact ⟨S, hS, hFS⟩
        · obtain ⟨S, hS, hFS⟩ := hYs'S y' h
          exact ⟨S, fun i => (Finset.mem_sdiff.mp (hS i)).1, hFS⟩
      · intro v hv
        by_cases hvC : v ∈ C
        · simp only [hC, cov, Finset.mem_filter] at hvC
          obtain ⟨_, S, hS, hFS, i, hi⟩ := hvC
          exact ⟨y, Finset.mem_insert_self _ _, S, hS, hFS, i, hi⟩
        · have hvV' : v ∈ V' := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
          obtain ⟨y', hy', S, hS, hFS, i, hi⟩ := hYs'cov v hvV'
          exact ⟨y', Finset.mem_insert_of_mem hy', S,
            fun i => (Finset.mem_sdiff.mp (hS i)).1, hFS, i, hi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      subst hV
      refine ⟨∅, Finset.empty_subset _, by simp, by simp, by simp⟩

end Cslib.Complexity.PermutationConsensus.HalvingCover
