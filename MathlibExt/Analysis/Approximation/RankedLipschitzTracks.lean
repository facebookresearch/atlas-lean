/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Ordered Lipschitz tracks through interval observations

A measurement prescribes a closed interval at a site and asks for a block of consecutive
tracks to hit it within a specified rank window. Two measurements force their blocks to
be ordered if even the Lipschitz allowance cannot bridge the gap between the intervals.
Finite chains of these constraints determine the earliest block starts. Nested families
of lower cones then give the tracks, including at sites without observations.
-/

public section

namespace MathlibExt.Analysis.Approximation

open Finset
open scoped NNReal

variable {I X : Type*}

/-- For any relation `R`, blocks of natural lengths `d i` can be placed in half-open
windows `[a i, b i)` with block `i` ending before or at the start of block `j` whenever
`R i j`, if and only if every finite `R`-walk fits its total length between the first
release and the last deadline. Single-vertex walks are included. -/
theorem exists_blocks_iff_chain_windows (R : I → I → Prop) (a b d : I → ℕ) :
    (∃ s : I → ℕ, (∀ i, a i ≤ s i ∧ s i + d i ≤ b i) ∧
      ∀ i j, R i j → s i + d i ≤ s j) ↔
    ∀ (p : ℕ → I) (n : ℕ), (∀ k < n, R (p k) (p (k + 1))) →
      a (p 0) + ∑ k ∈ range (n + 1), d (p k) ≤ b (p n) := by
  constructor
  · rintro ⟨s, hs, ho⟩ p n h
    have step : a (p 0) + ∑ k ∈ range n, d (p k) ≤ s (p n) := by
      induction n with
      | zero => simpa using (hs (p 0)).1
      | succ n ih =>
        rw [sum_range_succ, ← add_assoc]
        exact (Nat.add_le_add_right (ih fun k hk => h k (by omega)) _).trans
          (ho _ _ (h n (by omega)))
    rw [sum_range_succ, ← add_assoc]
    exact (Nat.add_le_add_right step _).trans (hs (p n)).2
  · intro h
    let A (i : I) := {m : ℕ | ∃ (p : ℕ → I) (n : ℕ), p n = i ∧
      (∀ k < n, R (p k) (p (k + 1))) ∧ m = a (p 0) + ∑ k ∈ range n, d (p k)}
    have seed (i : I) : a i ∈ A i := ⟨fun _ => i, 0, rfl, by simp, by simp⟩
    have finish (i : I) : ∀ m ∈ A i, m + d i ≤ b i := by
      rintro _ ⟨p, n, rfl, hp, rfl⟩
      simpa only [sum_range_succ, ← add_assoc] using h p n hp
    have bound (i : I) : BddAbove (A i) :=
      ⟨b i, fun m hm => (Nat.le_add_right _ _).trans (finish i m hm)⟩
    let s (i : I) := sSup (A i)
    have attained (i : I) : s i ∈ A i := Nat.sSup_mem ⟨_, seed i⟩ (bound i)
    refine ⟨s, fun i => ⟨le_csSup (bound i) (seed i), finish i _ (attained i)⟩, ?_⟩
    intro i j hij
    obtain ⟨p, n, hn, hp, he⟩ := attained i
    let q (k : ℕ) := if k ≤ n then p k else j
    have keep (k : ℕ) (hk : k ≤ n) : q k = p k := ite_eq_left hk
    have last : q (n + 1) = j := ite_eq_right (by omega)
    refine le_csSup (bound j) ⟨q, n + 1, last, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [keep k hlt.le, keep (k + 1) hlt]
        exact hp k hlt
      · rw [keep k le_rfl, hn, last]
        exact hij
    · have same : ∑ k ∈ range n, d (q k) = ∑ k ∈ range n, d (p k) := by
        exact sum_congr rfl fun k hk => congrArg d (keep k (mem_range.mp hk).le)
      rw [he, sum_range_succ, same, keep 0 (Nat.zero_le _), keep n le_rfl, hn, add_assoc]

/-- On a pseudometric space, `N` pointwise ordered real `K`-Lipschitz functions can meet
every closed interval `[L i, U i]` at `x i` on a block of `d i` consecutive ranks in
`[a i, b i)` if and only if each finite chain of strictly separated observations fits
its total demand between the first and last window endpoints. Separation means that the
next lower endpoint exceeds the current upper endpoint plus `K` times the site distance.
Demands are positive, ranks start at zero, and the family of observations may be infinite. -/
theorem exists_ranked_lipschitz_tracks_iff [PseudoMetricSpace X] (K : ℝ≥0) (N : ℕ)
    (x : I → X) (L U : I → ℝ) (a b d : I → ℕ) (hd : ∀ i, 0 < d i) (hb : ∀ i, b i ≤ N) :
    (∃ (f : Fin N → X → ℝ) (s : I → ℕ), Monotone f ∧ (∀ k, LipschitzWith K (f k)) ∧
      ∀ i, a i ≤ s i ∧ s i + d i ≤ b i ∧ ∀ k : Fin N, s i ≤ k.val → k.val < s i + d i →
        f k (x i) ∈ Set.Icc (L i) (U i)) ↔
    ∀ (p : ℕ → I) (n : ℕ),
      (∀ k < n, U (p k) + K * dist (x (p k)) (x (p (k + 1))) < L (p (k + 1))) →
      a (p 0) + ∑ k ∈ range (n + 1), d (p k) ≤ b (p n) := by
  let R (i j : I) := U i + K * dist (x i) (x j) < L j
  rw [← exists_blocks_iff_chain_windows R a b d]
  constructor
  · rintro ⟨f, s, mono, lip, hit⟩
    refine ⟨s, fun i => ⟨(hit i).1, (hit i).2.1⟩, ?_⟩
    intro i j hij
    have hi := (hit i).2.1.trans (hb i)
    have hj := (hit j).2.1.trans (hb j)
    have pi := hd i
    have pj := hd j
    by_contra! hlt
    let u : Fin N := ⟨s i + d i - 1, by omega⟩
    let v : Fin N := ⟨s j, by omega⟩
    have hm : f v (x j) ≤ f u (x j) := mono (show v ≤ u by simp [v, u]; omega) (x j)
    have hu := ((hit i).2.2 u (by simp [u]; omega) (by simp [u]; omega)).2
    have hv := ((hit j).2.2 v le_rfl (by simp [v, pj])).1
    have ht := (lip u).dist_le_mul (x j) (x i)
    rw [Real.dist_eq, dist_comm (x j)] at ht
    unfold R at hij
    linarith only [hm, hu, hv, hij, (le_abs_self _).trans ht]
  · rintro ⟨s, hs, ho⟩
    rcases isEmpty_or_nonempty I with he | hn
    · exact ⟨fun _ _ => 0, s, monotone_const, fun _ => (LipschitzWith.const _).weaken zero_le,
        fun i => isEmptyElim i⟩
    have aux (i j : I) (h : s i ≤ s j) : L i ≤ U j + K * dist (x j) (x i) := by
      by_contra! hlt
      have := ho j i hlt
      have := hd j
      omega
    have bound : BddAbove (Set.range s) := by
      refine ⟨N, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (Nat.le_add_right _ _).trans ((hs i).2.trans (hb i))
    obtain ⟨lo, hlo⟩ := Nat.sInf_mem (Set.range_nonempty s)
    obtain ⟨hi, hhi⟩ := Nat.sSup_mem (Set.range_nonempty s) bound
    have low (i : I) : s lo ≤ s i := hlo.trans_le (csInf_le (OrderBot.bddBelow _)
      (Set.mem_range_self i))
    have high (i : I) : s i ≤ s hi := (le_csSup bound (Set.mem_range_self i)).trans_eq hhi.symm
    let cone (i : I) (y : X) := L i - K * dist (x i) y
    let A (k : Fin N) (y : X) := {r : ℝ | ∃ i, (i = lo ∨ s i ≤ k.val) ∧ r = cone i y}
    let f (k : Fin N) (y : X) := sSup (A k y)
    have ne (k y) : (A k y).Nonempty := ⟨_, lo, Or.inl rfl, rfl⟩
    have below (k : Fin N) (y : X) (i : I) (h : i = lo ∨ s i ≤ k.val) : cone i y ≤ f k y := by
      refine le_csSup (s := A k y) ⟨U hi + K * dist (x hi) y, ?_⟩ ⟨i, h, rfl⟩
      rintro _ ⟨j, _, rfl⟩
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (x hi) y (x j)) K.coe_nonneg
      rw [dist_comm y (x j)] at ht
      unfold cone
      linarith only [ht, aux j hi (high j)]
    refine ⟨f, s, ?_, fun k => LipschitzWith.of_le_add_mul K ?_,
      fun i => ⟨(hs i).1, (hs i).2, ?_⟩⟩
    · intro k l hkl y
      refine csSup_le (ne k y) ?_
      rintro _ ⟨i, hi', rfl⟩
      exact below l y i (hi'.imp_right fun h => h.trans (Fin.le_iff_val_le_val.mp hkl))
    · intro y z
      refine csSup_le (ne k y) ?_
      rintro _ ⟨i, hi', rfl⟩
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (x i) y z) K.coe_nonneg
      have h := below k z i hi'
      unfold cone at h ⊢
      linarith only [h, ht]
    · intro k hk ht
      refine ⟨by simpa [cone] using below k (x i) i (Or.inr hk), csSup_le (ne k (x i)) ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      have hj' : L j ≤ U i + K * dist (x i) (x j) := by
        rcases hj with rfl | hj
        · exact aux _ _ (low i)
        · exact le_of_not_gt fun h => (not_le.mpr ht) ((ho i j h).trans hj)
      unfold cone
      rw [dist_comm]
      linarith only [hj']

end MathlibExt.Analysis.Approximation
