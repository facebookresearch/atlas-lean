/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.FragmentedSelections
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Grouping consecutive terms and testing finite selections -/

open Filter Finset Topology RealSeries
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace FragmentedSelectionsTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.5, Exercise 2.5.4(a,b), p. 97, https://www.jirka.org/ra/.
-- With the book's one-based indexing, the consecutive pairs omit the first term.
example (x : ℕ → ℝ) (L : ℝ) (hx : OrderedHasSum (fun k ↦ x (k+1)) L) :
    OrderedHasSum (fun k ↦ x (2*(k+1)) + x (2*(k+1)+1)) (L-x 1) := by
  have h (n : ℕ) : ∑ k ∈ range n, (x (2*(k+1)) + x (2*(k+1)+1)) =
      (∑ k ∈ range (2*n+1), x (k+1)) - x 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
        sum_range_succ (f := fun k ↦ x (k+1)) (2*n+1+1),
        sum_range_succ (f := fun k ↦ x (k+1)) (2*n+1)]
      rw [show 2*(n+1) = 2*n+1+1 by omega]; abel
  change Tendsto _ atTop _
  simp only [h]; exact (hx.comp (tendsto_atTop_mono (f := id) (fun n ↦ by dsimp; omega)
    tendsto_id : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop)).sub_const _

-- Pairs of alternating signs cancel, although the original terms do not even approach zero.
example : ∃ x : ℕ → ℝ, OrderedHasSum (fun k ↦ x (2*(k+1)) + x (2*(k+1)+1)) 0 ∧
    ¬ ∃ L, OrderedHasSum (fun k ↦ x (k+1)) L := by
  let x (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1
  have h (k : ℕ) : x (2*(k+1)) + x (2*(k+1)+1) = 0 := by simp [x]
  refine ⟨x, ?_, ?_⟩
  · simpa only [OrderedHasSum, h, sum_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · rintro ⟨L,hL⟩
    have H := (orderedHasSum_tendsto_zero _ _ hL).abs
    have he (k : ℕ) : |x (k+1)| = 1 := by dsimp [x]; split_ifs <;> norm_num
    have h01 := tendsto_nhds_unique H (show Tendsto (fun k : ℕ ↦ |x (k+1)|) atTop (𝓝 1) by
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
    norm_num at h01

-- Three isolated terms including zero have five switches (there is no switch before zero).
example : IsGreatest {v : ℝ | ∃ a : ℕ → ℝ, OrderedHasSum a 0 ∧
    (∀ n, |∑ k ∈ range n, a k| ≤ 1) ∧ v = |∑ k ∈ ({0,2,4} : Finset ℕ), a k|} 5 := by
  let s : Finset ℕ := {0,2,4}
  have hp : s.preimage Nat.succ Nat.succ_injective.injOn = {1,3} := by
    ext k; simp [s]
  have H := isGreatest_abs_selection s
  change IsGreatest _ ((selectionSwitches s : ℕ) : ℝ) at H
  rw [selectionSwitches, hp] at H
  have hc : (s \ {1,3}).card + (({1,3} : Finset ℕ) \ s).card = 5 := by decide
  simpa only [hc, Nat.cast_ofNat] using H

-- A growing initial segment with many isolated points added far ahead covers every fixed
-- index eventually, but one ordered zero-sum series has unbounded selected sums.
private def teeth (n : ℕ) : Finset ℕ := (range n).image (fun k ↦ n+2*k+1)
private def comb (n : ℕ) := range n ∪ teeth n

private lemma teeth_bound (n : ℕ) : n ≤ selectionSwitches (comb n) := by
  let s := comb n
  let t := s.preimage Nat.succ Nat.succ_injective.injOn
  have hh : teeth n ⊆ s \ t := by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    apply Finset.mem_sdiff.mpr; refine ⟨mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩),?_⟩
    intro H; rcases mem_union.mp (mem_preimage.mp H) with h | h
    · have := mem_range.mp h; omega
    · obtain ⟨j,_,hj⟩ := mem_image.mp h; omega
  have hc : (teeth n).card = n :=
    (card_image_of_injective _ (fun a b e ↦ by omega)).trans (card_range n)
  change n ≤ (s \ t).card + (t \ s).card
  have H := card_le_card hh; omega

example : (∀ k, ∀ᶠ n in atTop, k ∈ comb n) ∧
    ∃ a : ℕ → ℝ, OrderedHasSum a 0 ∧ ∀ C : ℝ, ∃ n, C < |∑ k ∈ comb n, a k| := by
  refine ⟨fun k ↦ ?_, exists_unbounded_selection_of_switches comb ?_⟩
  · filter_upwards [eventually_gt_atTop k] with n hn; exact mem_union_left _ (mem_range.mpr hn)
  · rintro ⟨C,hC⟩; obtain ⟨n,hn⟩ := exists_nat_gt C
    exact hn.not_ge ((Nat.cast_le.mpr (teeth_bound n)).trans (hC (Set.mem_range_self n)))

-- A persistent omission matters independently of fragmentation. Even convergence of all the
-- selected sums to some limit is not the assertion that they have the right limit.
example : ¬ ∀ (a : ℕ → ℝ) L, OrderedHasSum a L →
    Tendsto (fun n ↦ ∑ k ∈ (range n).erase 0, a k) atTop (𝓝 L) := by
  intro H; have h := (universal_selection_iff _).mp H |>.1 0
  obtain ⟨n,hn⟩ := h.exists
  exact (notMem_erase _ _) hn

-- Conversely, ordinary prefixes plus a single distant index remain universal, even though
-- successive selections need not be nested.
private def jump (n : ℕ) : Finset ℕ := insert (2*n+2) (range n)

example {G : Type*} [SeminormedAddCommGroup G] (a : ℕ → G) (L : G)
    (ha : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∑ k ∈ jump n, a k) atTop (𝓝 L) := by
  apply tendsto_selection_of_bounded_switches _ _ (C := 3) _ ha
  · intro k; filter_upwards [eventually_gt_atTop k] with n hn; simp [jump,hn]
  · intro n; let s := jump n; let t := s.preimage Nat.succ Nat.succ_injective.injOn
    have hp : s \ t ⊆ {n-1,2*n+2} := by
      intro k hk; simpa [s,t,jump] using (show (k = n-1 ∨ k = 2*n+2) by
        simp [s,t,jump] at hk; omega)
    have hm : t \ s ⊆ {2*n+1} := by
      intro k hk; simp [s,t,jump] at hk ⊢; omega
    have H := (card_le_card hp).trans (card_insert_le ..)
    have H' := card_le_card hm; simp at H H'
    change ((s \ t).card + (t \ s).card : ℕ) ≤ (3 : ℝ); exact_mod_cast (show _ ≤ 3 by omega)

-- Swapping the first two terms is not the identity, but from length two on it fixes each
-- prefix as a set. The switch criterion proves preservation of all ordered sums.
example : ∀ (a : ℕ → ℝ) L, OrderedHasSum a L → OrderedHasSum (a ∘ Equiv.swap 0 1) L := by
  apply (universal_permutation_iff_switches _).mpr
  let s (n : ℕ) := (range n).map (Equiv.swap (0 : ℕ) 1).toEmbedding
  have h (n : ℕ) (hn : 2 ≤ n) : s n = range n := by
    ext k; simp only [s, mem_map_equiv, mem_range]
    change Equiv.swap (0 : ℕ) 1 k < n ↔ k < n
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have hp (n : ℕ) : selectionSwitches (range (n+1)) = 1 := by
    have he : (range (n+1)).preimage Nat.succ Nat.succ_injective.injOn = range n := by
      ext k; simp
    have hs : range (n+1) \ range n = {n} := by ext k; simp; omega
    have ht : range n \ range (n+1) = ∅ := sdiff_eq_empty_iff_subset.mpr (range_mono (by omega))
    simp [selectionSwitches, he, hs, ht]
  apply Filter.Tendsto.bddAbove_range (a := (1 : ℝ))
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop 2] with n hn
  change 1 = (selectionSwitches (s n) : ℝ); rw [h n hn]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [hp]

end FragmentedSelectionsTest
