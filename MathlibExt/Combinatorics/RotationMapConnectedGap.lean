/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral gap of a connected regular graph with loops

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Lemma 2.9 (citing
N. Alon and V. Milman and others): a connected `D`-regular graph on `N` vertices with a loop at
every vertex is an `(N, D, λ)`-graph with `λ ≤ 1 - 1 / (D N²)` up to a constant. This file proves
the bound `λ ≤ 1 - 1 / (2 D N²)` for rotation maps:

* the upper side of the spectrum: for `x ⊥ 1`,
  `D ‖x‖² - ⟨x, A x⟩ = ½ ∑_{(v, i)} (x v - x w)²`, summed over all darts with `w = (Rot (v, i)).1`;
  a walk without repeated vertices from a maximum to a minimum of `x` has at most `N` darts, and
  the Cauchy–Schwarz inequality along it bounds the sum below by `‖x‖² / N²`;
* the lower side: `D ‖x‖² + ⟨x, A x⟩ = ½ ∑_{(v, i)} (x v + x w)² ≥ 2 ‖x‖²`, from the loops alone.

`isSpectralBound_of_abs_dotProduct_le` turns the two-sided quadratic-form bound into the norm
bound of `IsNDLambdaGraph`.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

open MathlibExt.Combinatorics.SpectralExpander

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- The rows-sum-to-degree identity in summed form: `∑ (A x) = |L| ∑ x`. -/
theorem sum_adjMatrix_mulVec_eq (G : RotationMap V L) (x : V → ℝ) :
    ∑ i, (G.adjMatrix *ᵥ x) i = Fintype.card L * ∑ i, x i := by
  have : ∑ i, (G.adjMatrix *ᵥ x) i = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix *ᵥ x) := by
    simp [dotProduct]
  rw [this, dotProduct_mulVec, ← mulVec_transpose, adjMatrix_transpose, adjMatrix_mulVec_one,
    smul_dotProduct, smul_eq_mul, one_dotProduct]

omit [DecidableEq V] in
private lemma sum_sq_fst (x : V → ℝ) :
    ∑ d : V × L, x d.1 ^ 2 = Fintype.card L * (x ⬝ᵥ x) := by
  rw [Fintype.sum_prod_type]
  simp [dotProduct, Finset.mul_sum, sq]

omit [DecidableEq V] in
private lemma sum_sq_rot (G : RotationMap V L) (x : V → ℝ) :
    ∑ d : V × L, x (G.rot d).1 ^ 2 = ∑ d : V × L, x d.1 ^ 2 :=
  Equiv.sum_comp (Function.Involutive.toPerm G.rot G.rot_rot) (fun d => x d.1 ^ 2)

private lemma sum_mul_rot (G : RotationMap V L) (x : V → ℝ) :
    ∑ d : V × L, x d.1 * x (G.rot d).1 = x ⬝ᵥ (G.adjMatrix *ᵥ x) := by
  rw [Fintype.sum_prod_type]
  simp only [dotProduct, adjMatrix_mulVec_apply, Finset.mul_sum]

/-- **Dirichlet form of a rotation map.** `∑_{(v, i)} (x v - x w)² = 2 (D ‖x‖² - ⟨x, A x⟩)`,
summed over all darts, with `w = (Rot (v, i)).1` and `D = |L|`. -/
theorem sum_sub_sq_eq (G : RotationMap V L) (x : V → ℝ) :
    ∑ d : V × L, (x d.1 - x (G.rot d).1) ^ 2 =
      2 * (Fintype.card L * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix *ᵥ x)) := by
  have h : ∀ d : V × L, (x d.1 - x (G.rot d).1) ^ 2 =
      x d.1 ^ 2 + x (G.rot d).1 ^ 2 - 2 * (x d.1 * x (G.rot d).1) := fun d => by ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_rot, sum_sq_fst,
    sum_mul_rot]
  ring

/-- **Signless Dirichlet form of a rotation map.**
`∑_{(v, i)} (x v + x w)² = 2 (D ‖x‖² + ⟨x, A x⟩)`, summed over all darts, with
`w = (Rot (v, i)).1` and `D = |L|`. -/
theorem sum_add_sq_eq (G : RotationMap V L) (x : V → ℝ) :
    ∑ d : V × L, (x d.1 + x (G.rot d).1) ^ 2 =
      2 * (Fintype.card L * (x ⬝ᵥ x) + x ⬝ᵥ (G.adjMatrix *ᵥ x)) := by
  have h : ∀ d : V × L, (x d.1 + x (G.rot d).1) ^ 2 =
      x d.1 ^ 2 + x (G.rot d).1 ^ 2 + 2 * (x d.1 * x (G.rot d).1) := fun d => by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_rot, sum_sq_fst,
    sum_mul_rot]
  ring

omit [DecidableEq V] in
/-- **Poincaré inequality for a connected rotation map.** If every vertex is reachable from every
other and `x` sums to zero, then `‖x‖² ≤ N² ∑_{(v, i)} (x v - x w)²`, where `N = |V|`. -/
theorem dotProduct_self_le_sum_sub_sq (G : RotationMap V L) (hconn : ∀ u v, G.Reachable u v)
    (x : V → ℝ) (hx : ∑ v, x v = 0) :
    x ⬝ᵥ x ≤ (Fintype.card V : ℝ) ^ 2 * ∑ d : V × L, (x d.1 - x (G.rot d).1) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [dotProduct]
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set T := ∑ d : V × L, (x d.1 - x (G.rot d).1) ^ 2 with hT
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  obtain ⟨a, ha⟩ := Finite.exists_max x
  obtain ⟨b, hb⟩ := Finite.exists_min x
  -- The maximum is nonnegative and the minimum nonpositive.
  have hsa : ∑ v, x v ≤ N * x a := by
    calc ∑ v, x v ≤ ∑ _v : V, x a := Finset.sum_le_sum fun v _ => ha v
      _ = N * x a := by simp [hN]
  have hsb : N * x b ≤ ∑ v, x v := by
    calc N * x b = ∑ _v : V, x b := by simp [hN]
      _ ≤ ∑ v, x v := Finset.sum_le_sum fun v _ => hb v
  have ha0 : 0 ≤ x a := by nlinarith
  have hb0 : x b ≤ 0 := by nlinarith
  -- `‖x‖² ≤ N (x a - x b)²`.
  have hnorm : x ⬝ᵥ x ≤ N * (x a - x b) ^ 2 := by
    calc x ⬝ᵥ x = ∑ v, x v ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _v : V, (x a - x b) ^ 2 :=
          Finset.sum_le_sum fun v _ =>
            sq_le_sq' (by linarith [ha v, hb v]) (by linarith [ha v, hb v])
      _ = N * (x a - x b) ^ 2 := by simp [hN]
  -- A walk from `a` to `b` without repeated vertices.
  obtain ⟨ls₀, h₀⟩ := hconn a b
  obtain ⟨ms, hend, -, hnd⟩ := G.exists_walkEnd_eq_nodup a ls₀
  rw [h₀] at hend
  set f : V × L → ℝ := fun d => x d.1 - x (G.rot d).1 with hf
  have htel : x a - x b = ((G.walkDarts a ms).map f).sum := by
    rw [← hend]; exact G.sub_walkEnd_eq_sum x a ms
  have hnd' : (G.walkDarts a ms).Nodup := hnd.of_map _
  set s := (G.walkDarts a ms).toFinset with hs
  have hsum : ((G.walkDarts a ms).map f).sum = ∑ d ∈ s, f d := (List.sum_toFinset f hnd').symm
  have hcard : (s.card : ℝ) ≤ N := by
    have h1 : s.card = ms.length := by
      rw [hs, List.toFinset_card_of_nodup hnd', length_walkDarts]
    have h2 : ms.length ≤ Fintype.card V := by
      have := hnd.length_le_card
      rwa [List.length_map, length_walkDarts] at this
    rw [hN, h1]; exact_mod_cast h2
  have hcs : (∑ d ∈ s, f d) ^ 2 ≤ s.card * ∑ d ∈ s, f d ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub : ∑ d ∈ s, f d ^ 2 ≤ T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs0 : 0 ≤ ∑ d ∈ s, f d ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab : (x a - x b) ^ 2 ≤ N * T := by
    rw [htel, hsum]
    calc (∑ d ∈ s, f d) ^ 2 ≤ s.card * ∑ d ∈ s, f d ^ 2 := hcs
      _ ≤ N * T := mul_le_mul hcard hsub hs0 hN0.le
  calc x ⬝ᵥ x ≤ N * (x a - x b) ^ 2 := hnorm
    _ ≤ N * (N * T) := mul_le_mul_of_nonneg_left hab hN0.le
    _ = N ^ 2 * T := by ring

/-- **Spectral gap of a connected regular graph with loops.** If every vertex of the rotation
map `G` is reachable from every other and every vertex carries a loop (a label `i` with
`Rot (v, i) = (v, i)`), then `G` is an `(N, D, 1 - 1 / (2 D N²))`-graph, where `N = |V|` and
`D = |L|` (O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Lemma 2.9, with
the explicit constant `2`). -/
theorem isNDLambdaGraph_of_reachable_of_loop (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) (hloop : ∀ v, ∃ i, G.rot (v, i) = (v, i)) :
    G.IsNDLambdaGraph (1 - 1 / (2 * Fintype.card L * Fintype.card V ^ 2)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : (Fintype.card V : ℝ) = 0 := by simp
    rw [this]
    simpa using isNDLambdaGraph_one G
  have : Nonempty L := ⟨(hloop (Classical.arbitrary V)).choose⟩
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set D : ℝ := (Fintype.card L : ℝ) with hD
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hden : 1 ≤ 2 * D * N ^ 2 := by nlinarith
  have hlam0 : 0 ≤ 1 - 1 / (2 * D * N ^ 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hc : D * (1 - 1 / (2 * D * N ^ 2)) = D - 1 / (2 * N ^ 2) := by
    field_simp
  refine ⟨hlam0, isSpectralBound_of_abs_dotProduct_le (adjMatrix_transpose G)
    (fun x hx => by rw [sum_adjMatrix_mulVec_eq, hx, mul_zero]) (by positivity) ?_⟩
  intro x hx
  rw [hc]
  have hxx : 0 ≤ x ⬝ᵥ x := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hg : 1 / (2 * N ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- Upper side, from connectivity.
  have hup : x ⬝ᵥ (G.adjMatrix *ᵥ x) ≤ (D - 1 / (2 * N ^ 2)) * (x ⬝ᵥ x) := by
    have h1 := G.dotProduct_self_le_sum_sub_sq hconn x hx
    rw [sum_sub_sq_eq, ← hN, ← hD] at h1
    have h2 : 1 / (2 * N ^ 2) * (x ⬝ᵥ x) ≤ D * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix *ᵥ x) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  -- Lower side, from the loops.
  have hlow : -((D - 1 / (2 * N ^ 2)) * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (G.adjMatrix *ᵥ x) := by
    choose l hl using hloop
    have hinj : Function.Injective fun v : V => (v, l v) := fun v w h => congrArg Prod.fst h
    have h1 : ∑ v, (x v + x v) ^ 2 ≤ ∑ d : V × L, (x d.1 + x (G.rot d).1) ^ 2 := by
      calc ∑ v, (x v + x v) ^ 2 = ∑ v, (x (v, l v).1 + x (G.rot (v, l v)).1) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hl v]
        _ = ∑ d ∈ Finset.univ.image fun v : V => (v, l v), (x d.1 + x (G.rot d).1) ^ 2 :=
            by rw [Finset.sum_image fun v _ w _ h => hinj h]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
    have h2 : ∑ v, (x v + x v) ^ 2 = 4 * (x ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h2, sum_add_sq_eq, ← hD] at h1
    nlinarith
  exact abs_le.2 ⟨hlow, hup⟩

end MathlibExt.Combinatorics.RotationMap
