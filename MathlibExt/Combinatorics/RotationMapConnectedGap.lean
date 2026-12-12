/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import MathlibExt.Combinatorics.RotationMapWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral gap of a connected regular graph with loops

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Lemma 2.5 (cf. N. Alon
and B. Sudakov, 2000): a connected non-bipartite `D`-regular graph on `N` vertices is an
`(N, D, λ)`-graph with `λ ≤ 1 - 1 / (D N²)`. This file proves the special case of rotation maps
with a loop at every vertex, with the weaker bound `λ ≤ 1 - 1 / (2 D N²)`, by a path and
Cauchy–Schwarz argument:

* the upper side of the spectrum: for `x ⊥ 1`,
  `D ‖x‖² - ⟨x, A x⟩ = ½ ∑_{(v, i)} (x v - x w)²`, summed over all darts with `w = (Rot (v, i)).1`;
  a walk without repeated vertices from a maximum to a minimum of `x` has at most `N` darts, and
  the Cauchy–Schwarz inequality along it bounds the sum below by `‖x‖² / N²`;
* the lower side: `D ‖x‖² + ⟨x, A x⟩ = ½ ∑_{(v, i)} (x v + x w)² ≥ 2 ‖x‖²`, from the loops alone.

`isSpectralBound_of_abs_dotProduct_le` turns the two-sided quadratic-form bound into the norm
bound of `IsNDLambdaGraph`. The consequences for the walk parameter `walkLambda`
(`walkLambda_le_of_reachable_of_half_loops`, `walkLambda_sq_le_of_reachable_of_loop`,
`walkLambda_le_of_reachable_of_loop`) are the inverse-polynomial gaps that start Reingold's
algorithm.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

open MathlibExt.Combinatorics.SpectralExpander
open scoped BigOperators

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- **Summing the adjacency operator.** `∑ (A x) = |L| ∑ x`: the adjacency matrix is symmetric
and its rows sum to `|L|`, so its columns do too. -/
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

/-- **Spectral gap of a connected regular graph with self-loops.** If every vertex of the rotation
map `G` is reachable from every other and every vertex carries a self-loop (a label `i` with
`(Rot (v, i)).1 = v`), then `G` is an `(N, D, 1 - 1 / (2 D N²))`-graph, where `N = |V|` and
`D = |L|`. This is the special case, for graphs with a loop at every vertex and with the weaker
constant `1 / (2 D N²)`, of O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008),
Lemma 2.5 (cf. N. Alon and B. Sudakov, 2000), which gives `λ ≤ 1 - 1 / (D N²)` for connected
non-bipartite `D`-regular graphs; the proof here bounds the Dirichlet form along a path and uses
the self-loops for the bottom of the spectrum. -/
theorem isNDLambdaGraph_of_reachable_of_selfLoop (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) (hloop : ∀ v, ∃ i, (G.rot (v, i)).1 = v) :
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

/-- **Spectral gap of a connected regular graph with fixed-point loops.** The special case of
`isNDLambdaGraph_of_reachable_of_selfLoop` where every vertex has a label `i` with
`Rot (v, i) = (v, i)`: `G` is an `(N, D, 1 - 1 / (2 D N²))`-graph. -/
theorem isNDLambdaGraph_of_reachable_of_loop (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) (hloop : ∀ v, ∃ i, G.rot (v, i) = (v, i)) :
    G.IsNDLambdaGraph (1 - 1 / (2 * Fintype.card L * Fintype.card V ^ 2)) :=
  G.isNDLambdaGraph_of_reachable_of_selfLoop hconn fun v =>
    (hloop v).imp fun _ h => congrArg Prod.fst h

/-! ### The walk parameter -/

/-- **Rotation maps on at most one vertex.** If `|V| ≤ 1`, then `G` is an `(N, D, 0)`-graph: the
only vector orthogonal to the constants is zero. -/
theorem isNDLambdaGraph_zero_of_card_le_one (G : RotationMap V L) (hV : Fintype.card V ≤ 1) :
    G.IsNDLambdaGraph 0 := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  have hx0 : x = 0 := by
    funext v
    have hall : ∀ w, w = v := fun w => Fintype.card_le_one_iff.1 hV w v
    have hs : ∑ w, x w = x v :=
      Finset.sum_eq_single v (fun w _ hw => absurd (hall w) hw) (by simp)
    simpa [hs] using hx
  subst hx0
  simp

/-- **Walk parameter from an `(N, D, λ)` bound.** For `c ≥ 0`, if `G` is an `(N, D, c)`-graph
whenever it has a label, then `walkLambda G ≤ c`; without labels the normalized walk is zero. -/
theorem walkLambda_le_of_isNDLambdaGraph (G : RotationMap V L) {c : ℝ} (hc : 0 ≤ c)
    (h : Nonempty L → G.IsNDLambdaGraph c) : G.walkLambda ≤ c := by
  rcases isEmpty_or_nonempty L with hL | hL
  · refine G.walkLambda_le_of_bound ⟨hc, fun f _ => ?_⟩
    have h0 : (𝔼 v, (G.normalizedWalk f v) ^ 2) = 0 := by simp [normalizedWalk]
    rw [h0, Fintype.expect_eq_sum_div_card]
    exact mul_nonneg (sq_nonneg c)
      (div_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg (f v)) (Nat.cast_nonneg _))
  · exact G.walkLambda_le_of_bound ((G.isWalkBound_iff_isNDLambdaGraph c).2 (h hL))

omit [DecidableEq V] in
/-- The walk parameter is nonnegative. -/
private lemma walkLambda_nonneg' (G : RotationMap V L) : 0 ≤ G.walkLambda := by
  unfold walkLambda
  exact Real.sInf_nonneg fun _ h => h.1

omit [DecidableEq V] in
/-- **A connected regular multigraph with half its edges self-loops has an inverse-polynomial
spectral gap.** Let `G` be a rotation map on `N = |V|` vertices with labels `L`, `D = |L|`, in
which every vertex is reachable from every other. If at least half of the labels at every vertex
are self-loops (`D ≤ 2 · #{i | (Rot (v, i)).1 = v}`), then
`walkLambda G ≤ 1 - 1 / (2 N² D²)`. This constant is derived here from
`isNDLambdaGraph_of_reachable_of_selfLoop`, which gives the stronger `1 - 1 / (2 D N²)`; the
inverse-polynomial gap is the starting point of O. Reingold, *Undirected connectivity in
log-space*, J. ACM 55 (2008). -/
theorem walkLambda_le_of_reachable_of_half_loops (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v)
    (hloop : ∀ v, Fintype.card L ≤ 2 * Nat.card {i : L // (G.rot (v, i)).1 = v}) :
    G.walkLambda ≤ 1 - 1 / (2 * Fintype.card V ^ 2 * Fintype.card L ^ 2) := by
  classical
  have hc0 : 0 ≤ 1 - 1 / (2 * (Fintype.card V : ℝ) ^ 2 * (Fintype.card L : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · simp [h]
    rcases Nat.eq_zero_or_pos (Fintype.card L) with h' | h'
    · simp [h']
    have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
    have hD : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast h'
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 * (Fintype.card L : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) (one_le_pow₀ hD)
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  refine G.walkLambda_le_of_isNDLambdaGraph hc0 fun hL => ?_
  have hl : ∀ v, ∃ i, (G.rot (v, i)).1 = v := by
    intro v
    by_contra hne
    simp only [not_exists] at hne
    have h0 : Nat.card {i : L // (G.rot (v, i)).1 = v} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun p => hne p.1 p.2⟩
    have h1 := hloop v
    have h2 : 0 < Fintype.card L := Fintype.card_pos
    omega
  refine (G.isNDLambdaGraph_of_reachable_of_selfLoop hconn hl).mono ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  generalize (Fintype.card V : ℝ) = N at *
  generalize (Fintype.card L : ℝ) = D at *
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have hp : 0 < 2 * N ^ 2 * D := mul_pos (mul_pos two_pos (pow_pos hN0 2)) hD0
  have hm := mul_le_mul_of_nonneg_left hD hp.le
  have hle : 1 / (2 * N ^ 2 * D ^ 2) ≤ 1 / (2 * D * N ^ 2) :=
    one_div_le_one_div_of_le (mul_pos (mul_pos two_pos hD0) (pow_pos hN0 2)) (by nlinarith)
  linarith

omit [DecidableEq V] in
/-- **A connected regular multigraph with self-loops has an inverse-polynomial spectral gap.**
Let `G` be a rotation map on `N = |V|` vertices with labels `L`, `D = |L|`, in which every vertex
is reachable from every other and every vertex carries at least one self-loop. Then
`walkLambda G ^ 2 ≤ 1 - 1 / (D N³)`. This constant is derived here from
`isNDLambdaGraph_of_reachable_of_selfLoop` (for `N = 1` the walk parameter is `0`); the
inverse-polynomial gap is the starting point of O. Reingold, *Undirected connectivity in
log-space*, J. ACM 55 (2008). -/
theorem walkLambda_sq_le_of_reachable_of_loop (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) (hloop : ∀ v, ∃ i, (G.rot (v, i)).1 = v) :
    G.walkLambda ^ 2 ≤ 1 - 1 / (Fintype.card L * Fintype.card V ^ 3) := by
  classical
  have h0 := G.walkLambda_nonneg'
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 := G.walkLambda_le_of_isNDLambdaGraph zero_le_one fun _ => G.isNDLambdaGraph_one
    have e : (1 : ℝ) - 1 / (Fintype.card L * Fintype.card V ^ 3) = 1 := by simp
    rw [e]
    nlinarith
  have : Nonempty L := ⟨(hloop (Classical.arbitrary V)).choose⟩
  have hN1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hD : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  rcases hN1.eq_or_lt with hN | hN
  · have h1 := G.walkLambda_le_of_isNDLambdaGraph le_rfl fun _ =>
      G.isNDLambdaGraph_zero_of_card_le_one hN.symm.le
    have hz : G.walkLambda = 0 := le_antisymm h1 h0
    rw [hz, ← hN, Nat.cast_one, one_pow, mul_one]
    have := div_le_one_of_le₀ hD (by linarith)
    nlinarith
  have hN2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have hμ0 : 0 ≤ 1 - 1 / (2 * (Fintype.card L : ℝ) * (Fintype.card V : ℝ) ^ 2) := by
    rw [sub_nonneg, div_le_one (mul_pos (mul_pos two_pos (by linarith)) (pow_pos (by linarith) 2))]
    nlinarith
  have hμ := G.walkLambda_le_of_isNDLambdaGraph hμ0 fun _ =>
    G.isNDLambdaGraph_of_reachable_of_selfLoop hconn hloop
  have hsq := pow_le_pow_left₀ h0 hμ 2
  generalize G.walkLambda = lam at *
  generalize (Fintype.card V : ℝ) = N at *
  generalize (Fintype.card L : ℝ) = D at *
  have hN0 : N ≠ 0 := by linarith
  have hD0 : D ≠ 0 := by linarith
  have hDN : 0 < D * N ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
  set t := 1 / (D * N ^ 3) with ht
  have ht0 : 0 < t := div_pos one_pos hDN
  have htm : t * (D * N ^ 3) = 1 := by rw [ht]; exact one_div_mul_cancel hDN.ne'
  have hrw : 1 / (2 * D * N ^ 2) = N * t / 2 := by
    rw [ht]; field_simp
  rw [hrw] at hsq
  have h1 : N ^ 2 * t ≤ 1 := by
    calc N ^ 2 * t = N ^ 2 * t * 1 := by ring
      _ ≤ N ^ 2 * t * (D * N) := mul_le_mul_of_nonneg_left (by nlinarith)
          (mul_nonneg (sq_nonneg N) ht0.le)
      _ = t * (D * N ^ 3) := by ring
      _ = 1 := htm
  nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h1),
    mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ N - 2)]

omit [DecidableEq V] in
/-- **A connected regular multigraph with self-loops has an inverse-polynomial spectral gap,
unsquared form.** Under the hypotheses of `walkLambda_sq_le_of_reachable_of_loop`,
`walkLambda G ≤ 1 - 1 / (8 D N³)`. This constant is derived here from
`isNDLambdaGraph_of_reachable_of_selfLoop`; the inverse-polynomial gap is the starting point of
O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008). -/
theorem walkLambda_le_of_reachable_of_loop (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) (hloop : ∀ v, ∃ i, (G.rot (v, i)).1 = v) :
    G.walkLambda ≤ 1 - 1 / (8 * Fintype.card L * Fintype.card V ^ 3) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hc : Fintype.card V = 0 := Fintype.card_eq_zero_iff.2 hV
    simpa [hc] using G.walkLambda_le_of_isNDLambdaGraph zero_le_one fun _ => G.isNDLambdaGraph_one
  have : Nonempty L := ⟨(hloop (Classical.arbitrary V)).choose⟩
  have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hμ0 : 0 ≤ 1 - 1 / (2 * (Fintype.card L : ℝ) * (Fintype.card V : ℝ) ^ 2) := by
    rw [sub_nonneg, div_le_one (mul_pos (mul_pos two_pos (by linarith)) (pow_pos (by linarith) 2))]
    nlinarith
  have hμ := G.walkLambda_le_of_isNDLambdaGraph hμ0 fun _ =>
    G.isNDLambdaGraph_of_reachable_of_selfLoop hconn hloop
  generalize G.walkLambda = lam at *
  generalize (Fintype.card V : ℝ) = N at *
  generalize (Fintype.card L : ℝ) = D at *
  have hpos : 0 < 2 * D * N ^ 2 := mul_pos (mul_pos two_pos (by linarith)) (pow_pos (by linarith) 2)
  have hle : 1 / (8 * D * N ^ 3) ≤ 1 / (2 * D * N ^ 2) :=
    one_div_le_one_div_of_le hpos
      (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 4 * N) hpos.le])
  linarith

omit [DecidableEq V] in
/-- **A connected regular multigraph with self-loops has an inverse-polynomial spectral gap.**
Let `G` be a `D`-regular multigraph on `N` vertices, given by a rotation map on `V` with labels
`L` (`N = |V|`, `D = |L|`), in which every vertex is reachable from every other, and let
`walkLambda G` be its spectral expansion.
(1) If at least half of the edges at every vertex are self-loops
(`D ≤ 2 · #{i | (Rot (v, i)).1 = v}` for every `v`), then `walkLambda G ≤ 1 - 1 / (2 N² D²)`.
(2) If every vertex carries at least one self-loop, then `walkLambda G ^ 2 ≤ 1 - 1 / (D N³)`
and `walkLambda G ≤ 1 - 1 / (8 D N³)`.
These are the inverse-polynomial gaps that start Reingold's algorithm (O. Reingold, *Undirected
connectivity in log-space*, J. ACM 55 (2008); S. Arora and B. Barak, *Computational Complexity: A
Modern Approach*, Cambridge University Press, 2009; S. Hoory, N. Linial and A. Wigderson,
*Expander graphs and their applications*, Bull. Amer. Math. Soc. 43 (2006)). The parts are
`walkLambda_le_of_reachable_of_half_loops`, `walkLambda_sq_le_of_reachable_of_loop` and
`walkLambda_le_of_reachable_of_loop`. -/
theorem walkLambda_spectralGap_of_reachable (G : RotationMap V L)
    (hconn : ∀ u v, G.Reachable u v) :
    ((∀ v, Fintype.card L ≤ 2 * Nat.card {i : L // (G.rot (v, i)).1 = v}) →
        G.walkLambda ≤ 1 - 1 / (2 * Fintype.card V ^ 2 * Fintype.card L ^ 2)) ∧
      ((∀ v, ∃ i, (G.rot (v, i)).1 = v) →
        G.walkLambda ^ 2 ≤ 1 - 1 / (Fintype.card L * Fintype.card V ^ 3) ∧
          G.walkLambda ≤ 1 - 1 / (8 * Fintype.card L * Fintype.card V ^ 3)) :=
  ⟨G.walkLambda_le_of_reachable_of_half_loops hconn, fun hloop =>
    ⟨G.walkLambda_sq_le_of_reachable_of_loop hconn hloop,
      G.walkLambda_le_of_reachable_of_loop hconn hloop⟩⟩

end MathlibExt.Combinatorics.RotationMap
