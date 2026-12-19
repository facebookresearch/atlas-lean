/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapConnectedGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walks of every length in an expander

If a `D`-regular multigraph on `N` vertices is an `(N, D, λ)`-graph and `λ^m N < 1`, then
between every two vertices there is a walk of length exactly `m`; in particular the diameter is
`O(log N / log (1/λ))` (O. Reingold, *Undirected ST-connectivity in log-space*, ECCC TR04-094
(2004), Proposition 2.2, proved there through vertex expansion; S. Vadhan, *Pseudorandomness*
(2012), Problem 4.2 (3)). This is the rotation-map version of
`SpectralExpander.exists_walk_length_eq_of_pow_mul_lt` in
`MathlibExt.Combinatorics.SimpleGraph.ExpanderWalk`, which is stated for simple graphs; rotation
maps allow loops and parallel edges.

The proof follows the vector `A^m e_v`, where `e_v` is the indicator of `v`: a positive entry
at `u` gives a walk of length `m` from `u` to `v` (`exists_walk_of_adjMatrix_pow_mulVec_pos`).
Writing `e_v = 1 / N + y` with `y ⊥ 1` and `‖y‖ ≤ 1`, the constant part becomes `D^m / N` and the
rest has norm at most `(D λ)^m`, which is smaller than `D^m / N` when `λ^m N < 1`.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

open MathlibExt.Combinatorics.SpectralExpander

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- **Positive entries of `A^m e_v` are walks.** If the entry at `w` of `A^m` applied to the
indicator vector of `v` is positive, then some label list of length `m` leads from `w` to `v`. -/
theorem exists_walk_of_adjMatrix_pow_mulVec_pos (G : RotationMap V L) (v : V) (m : ℕ) (w : V)
    (hw : 0 < (G.adjMatrix ^ m *ᵥ fun x => if x = v then (1 : ℝ) else 0) w) :
    ∃ ls : List L, ls.length = m ∧ G.walkEnd w ls = v := by
  induction m generalizing w with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    by_contra hne
    have hwv : w ≠ v := fun h => hne (by rw [walkEnd_nil, h])
    simp [hwv] at hw
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, adjMatrix_mulVec_apply] at hw
    have : ∃ i, 0 < (G.adjMatrix ^ m *ᵥ fun x => if x = v then (1 : ℝ) else 0)
        (G.rot (w, i)).1 := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      exact absurd hw (not_lt.2 (Finset.sum_nonpos fun i _ => hc i))
    obtain ⟨i, hi⟩ := this
    obtain ⟨ls, hl, hend⟩ := ih _ hi
    exact ⟨i :: ls, by simp [hl], hend⟩

/-- **Powers of the adjacency matrix on constants.** `A^m 1 = D^m 1`. -/
theorem adjMatrix_pow_mulVec_one (G : RotationMap V L) (m : ℕ) :
    G.adjMatrix ^ m *ᵥ (1 : V → ℝ) = ((Fintype.card L : ℝ) ^ m) • (1 : V → ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, adjMatrix_mulVec_one, smul_smul, pow_succ]

/-- **Iterating the spectral bound.** For an `(N, D, λ)`-graph and `y ⊥ 1`, the vector `A^k y`
is orthogonal to the constants and `‖A^k y‖² ≤ ((D λ)^k)² ‖y‖²`. -/
theorem IsNDLambdaGraph.pow_mulVec {G : RotationMap V L} {lam : ℝ} (h : G.IsNDLambdaGraph lam)
    (y : V → ℝ) (hy : ∑ w, y w = 0) (k : ℕ) :
    ∑ w, (G.adjMatrix ^ k *ᵥ y) w = 0 ∧
      (G.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.adjMatrix ^ k *ᵥ y) ≤
        (((Fintype.card L : ℝ) * lam) ^ k) ^ 2 * (y ⬝ᵥ y) := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hs, hb⟩ := ih
    rw [pow_succ', ← mulVec_mulVec]
    refine ⟨by rw [sum_adjMatrix_mulVec_eq, hs, mul_zero], ?_⟩
    calc _ ≤ ((Fintype.card L : ℝ) * lam) ^ 2 *
          ((G.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.adjMatrix ^ k *ᵥ y)) := h.2 _ hs
      _ ≤ ((Fintype.card L : ℝ) * lam) ^ 2 *
          ((((Fintype.card L : ℝ) * lam) ^ k) ^ 2 * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by ring

/-- **Walks of every length in an expander.** If the rotation map `G` with at least one label is
an `(N, D, λ)`-graph and `λ^m N < 1`, then between every two vertices `u` and `v` there is a walk
of length exactly `m` (O. Reingold, *Undirected ST-connectivity in log-space*, ECCC TR04-094
(2004), Proposition 2.2, proved there through vertex expansion; S. Vadhan, *Pseudorandomness*
(2012), Problem 4.2 (3); the simple-graph version is
`SpectralExpander.exists_walk_length_eq_of_pow_mul_lt`). -/
theorem exists_walk_of_isNDLambdaGraph [Nonempty L] {G : RotationMap V L} {lam : ℝ} {m : ℕ}
    (h : G.IsNDLambdaGraph lam) (hlen : lam ^ m * Fintype.card V < 1) (u v : V) :
    ∃ ls : List L, ls.length = m ∧ G.walkEnd u ls = v := by
  have hV : Nonempty V := ⟨u⟩
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD0 : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  obtain ⟨e, he⟩ : ∃ e : V → ℝ, e = fun x => if x = v then (1 : ℝ) else 0 := ⟨_, rfl⟩
  set c : ℝ := 1 / Fintype.card V with hc
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ w, y w = e w - c := ⟨fun w => e w - c, fun _ => rfl⟩
  have hesum : ∑ w, e w = 1 := by simp [he]
  have hysum : ∑ w, y w = 0 := by
    simp only [hy, Finset.sum_sub_distrib, hesum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hc]
    field_simp
    ring
  have hyy : y ⬝ᵥ y ≤ 1 := by
    have h1 : e ⬝ᵥ e = 1 := by simp [he, dotProduct]
    have h2 : e ⬝ᵥ e = Fintype.card V * c ^ 2 + y ⬝ᵥ y := by
      have : ∀ w, e w * e w = c ^ 2 + 2 * c * y w + y w * y w := fun w => by rw [hy]; ring
      simp only [dotProduct, this, Finset.sum_add_distrib, ← Finset.mul_sum, hysum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    nlinarith [sq_nonneg c]
  have hdec : e = c • (1 : V → ℝ) + y := by
    funext w; simp [hy]
  obtain ⟨-, hz⟩ := h.pow_mulVec y hysum m
  set z := G.adjMatrix ^ m *ᵥ y with hzdef
  have hval : (G.adjMatrix ^ m *ᵥ e) u = c * (Fintype.card L : ℝ) ^ m + z u := by
    rw [hdec, mulVec_add, mulVec_smul, adjMatrix_pow_mulVec_one]
    simp [hzdef, mul_comm]
  have hzu : z u ^ 2 ≤ ((Fintype.card L : ℝ) ^ m * lam ^ m) ^ 2 := by
    have h1 : z u * z u ≤ z ⬝ᵥ z :=
      Finset.single_le_sum (f := fun w => z w * z w) (fun w _ => mul_self_nonneg _)
        (Finset.mem_univ u)
    have h2 : (((Fintype.card L : ℝ) * lam) ^ m) ^ 2 * (y ⬝ᵥ y) ≤
        (((Fintype.card L : ℝ) * lam) ^ m) ^ 2 := by
      nlinarith [sq_nonneg (((Fintype.card L : ℝ) * lam) ^ m)]
    rw [← mul_pow, sq]
    linarith
  have hlt : (Fintype.card L : ℝ) ^ m * lam ^ m < c * (Fintype.card L : ℝ) ^ m := by
    have hl : lam ^ m < c := by rw [hc, lt_div_iff₀ hN0]; exact hlen
    have hDm : 0 < (Fintype.card L : ℝ) ^ m := pow_pos hD0 m
    nlinarith
  have hlm0 : 0 ≤ (Fintype.card L : ℝ) ^ m * lam ^ m := by
    have := h.1; positivity
  have habs : |z u| < c * (Fintype.card L : ℝ) ^ m := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    calc z u ^ 2 ≤ ((Fintype.card L : ℝ) ^ m * lam ^ m) ^ 2 := hzu
      _ < (c * (Fintype.card L : ℝ) ^ m) ^ 2 := by
        exact pow_lt_pow_left₀ hlt hlm0 two_ne_zero
  have hpos : 0 < (G.adjMatrix ^ m *ᵥ e) u := by
    rw [hval]; linarith [neg_abs_le (z u)]
  rw [he] at hpos
  exact G.exists_walk_of_adjMatrix_pow_mulVec_pos v m u hpos

end MathlibExt.Combinatorics.RotationMap
