/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.WindowLimsupProfiles
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tail bounds, finite exceptions and overlapping windows -/

open Filter Set Real

namespace WindowLimsupProfilesTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.3, Exercise 2.3.19, p. 83, https://www.jirka.org/ra/.
-- The same cutoff works for both strict inequalities.
example {x : ℕ → ℝ} (hx : ∃ B : ℝ, ∀ n, |x n| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ k ≥ M, x k - limsup x atTop < ε ∧ liminf x atTop - x k < ε := by
  obtain ⟨B,hB⟩ := hx
  have h₁ := isBoundedUnder_of_eventually_le (f := atTop)
    (Eventually.of_forall (fun n ↦ (abs_le.mp (hB n)).2))
  have h₂ := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall (fun n ↦ (abs_le.mp (hB n)).1))
  apply eventually_atTop.mp
  filter_upwards [eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup x atTop) hε) h₁,
    eventually_lt_of_lt_liminf (sub_lt_self (liminf x atTop) hε) h₂] with k hk₁ hk₂
  exact ⟨by linarith, by linarith⟩

private def W : Fin 3 → Set ℕ := ![univ, {n | 0 < n ∧ n % 2 = 0}, {n | 0 < n ∧ n % 2 = 1}]
private def y : Fin 3 → ℝ := ![4, 0, 0]

private lemma infW (i : Fin 3) : (W i).Infinite := by
  apply Nat.frequently_atTop_iff_infinite.mp; apply frequently_atTop.mpr; intro N
  fin_cases i
  · exact ⟨N, le_rfl, show N ∈ (Set.univ : Set ℕ) from Set.mem_univ N⟩
  · exact ⟨2*N+2,by omega,by change 0 < 2*N+2 ∧ (2*N+2)%2 = 0; omega⟩
  · exact ⟨2*N+1,by omega,by change 0 < 2*N+1 ∧ (2*N+1)%2 = 1; omega⟩

private lemma cov : WindowAlmostCover W 0 {1,2} := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro _; rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1,by simp, by change 0 < n ∧ n%2 = 0; exact ⟨hn,h⟩⟩
  · exact ⟨2,by simp, by change 0 < n ∧ n%2 = 1; exact ⟨hn,h⟩⟩

-- Neither parity window contains all of the whole window. Even their union misses zero.
example : WindowAlmostCover W 0 {1,2} ∧ (0 : ℕ) ∈ W 0 ∧ (0 : ℕ) ∉ W 1 ∪ W 2 ∧
    ¬ WindowAlmostCover W 0 {1} ∧ ¬ WindowAlmostCover W 0 {2} := by
  refine ⟨cov, by simp [W], by simp [W], ?_, ?_⟩
  · intro H; obtain ⟨N,hN⟩ := eventually_atTop.mp H
    obtain ⟨j,hj,hh⟩ := hN (2*N+1) (by omega) (by simp [W]); simp only [Finset.mem_singleton] at hj
    subst j; change 0 < 2*N+1 ∧ (2*N+1)%2 = 0 at hh; omega
  · intro H; obtain ⟨N,hN⟩ := eventually_atTop.mp H
    obtain ⟨j,hj,hh⟩ := hN (2*N+2) (by omega) (by simp [W]); simp only [Finset.mem_singleton] at hj
    subst j; change 0 < 2*N+2 ∧ (2*N+2)%2 = 1 at hh; omega

-- Asking for limsups 4,0,0 on these three windows has least uniform error 2.
example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
    ∀ i, |limsup x (atTop ⊓ 𝓟 (W i)) - y i| ≤ r} 2 := by
  let D := insert (0 : ℝ) {d | ∃ (i : Fin 3) (J : Finset (Fin 3)) (hJ : J.Nonempty),
    WindowAlmostCover W i J ∧ d = y i - J.sup' hJ y}
  have hmem : (4 : ℝ) ∈ D := by
    refine Or.inr ⟨0,{1,2},by simp,cov,?_⟩; norm_num [y, Finset.sup'_insert]
  have hub : (4 : ℝ) ∈ upperBounds D := by
    rintro d (rfl | ⟨i,J,hJ,_,rfl⟩)
    · norm_num
    · obtain ⟨j,_,he⟩ := J.exists_mem_eq_sup' hJ y; rw [he]
      fin_cases i <;> fin_cases j <;> norm_num [y]
  have hs : sSup D = 4 := (show IsGreatest D 4 from ⟨hmem,hub⟩).csSup_eq
  have H := isLeast_window_limsup_error W infW y
  change IsLeast _ (sSup D / 2) at H
  rw [hs, show (4 : ℝ) / 2 = 2 by norm_num] at H; exact H

-- In particular the exact target is ruled out by the two-window cover, not a singleton cover.
example : ¬ ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
    ∀ i, limsup x (atTop ⊓ 𝓟 (W i)) = y i := by
  rintro ⟨x,hx,h⟩
  have hc := (exists_window_limsup_in_bands_iff W infW y y).mp
    ⟨x,hx,fun i ↦ by simp [h i]⟩ 0 {1,2} (by simp) cov
  norm_num [y, Finset.sup'_insert] at hc

-- Positive band feasibility: the whole-window lower bound 2 can be achieved even
-- though the odd-window upper bound is only 1. Every almost cover of the whole window
-- must contain either the whole window or the even window.
example : ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧ ∀ i,
    limsup x (atTop ⊓ 𝓟 (W i)) ∈ Icc ((![2, 0, 0] : Fin 3 → ℝ) i) ((![4, 2, 1] : Fin 3 → ℝ) i) := by
  let l : Fin 3 → ℝ := ![2, 0, 0]
  let u : Fin 3 → ℝ := ![4, 2, 1]
  apply (exists_window_limsup_in_bands_iff W infW l u).mpr
  intro i J hJ hc
  by_cases hi : i = 0
  · subst i
    obtain ⟨N,hN⟩ := eventually_atTop.mp hc
    obtain ⟨j,hj,hm⟩ := hN (2*N+2) (by omega) (by simp [W])
    apply le_trans _ (J.le_sup' u hj)
    fin_cases j <;> first | solve | norm_num [l,u] | change 0 < 2*N+2 ∧ (2*N+2)%2 = 1 at hm; omega
  · obtain ⟨j,hj⟩ := hJ
    apply le_trans _ (J.le_sup' u hj)
    fin_cases i <;> fin_cases j <;> norm_num [l,u] at *

-- Independent labels do not require disjoint windows: the residue 0 modulo 3 is shared,
-- while residues 1 and 2 provide infinitely many private indices.
private def V (i : Bool) : Set ℕ := {n | n%3 = 0 ∨ n%3 = if i then 1 else 2}

private lemma privateV (i : Bool) : {n ∈ V i | ∀ j, j ≠ i → n ∉ V j}.Infinite := by
  apply Nat.frequently_atTop_iff_infinite.mp; apply frequently_atTop.mpr; intro N
  cases i
  · refine ⟨3*N+2, by omega, ?_⟩
    have hm : (3*N+2)%3 = 2 := by omega
    simp [V,hm]
  · refine ⟨3*N+1, by omega, ?_⟩
    have hm : (3*N+1)%3 = 1 := by omega
    simp [V,hm]

example (z : Bool → ℝ) : ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
    ∀ i, limsup x (atTop ⊓ 𝓟 (V i)) = z i := by
  have hi (i : Bool) : (V i).Infinite := (privateV i).mono (Set.sep_subset _ _)
  exact (all_window_limsup_profiles_iff V hi).mpr privateV z

-- Conversely, the whole/even/odd family cannot realize every label vector: beyond
-- the first index, the whole window has no private positions at all.
example : ¬ ∀ z : Fin 3 → ℝ, ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
    ∀ i, limsup x (atTop ⊓ 𝓟 (W i)) = z i := by
  intro h
  have hp := (all_window_limsup_profiles_iff W infW).mp h 0
  have hf := Nat.frequently_atTop_iff_infinite.mpr hp
  obtain ⟨n, ⟨hn,hpriv⟩, hcov⟩ := (hf.and_eventually cov).exists
  obtain ⟨j,hj,hjn⟩ := hcov hn
  exact hpriv j (by rintro rfl; norm_num at hj) hjn

end WindowLimsupProfilesTest
