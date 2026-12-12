/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Graham–Lovász inverse of a tree distance matrix

For a root vertex in a tree, every other vertex has just one neighbor closer to the root.
This computes the Laplacian of the distance-to-root function. Its edge energy counts all
edges, yielding the constant obtained by multiplying the distance matrix by the degree-defect
vector. Together the two identities verify a right inverse.
-/

open SimpleGraph Matrix Finset

namespace TreeInverse

variable {V : Type*}

private noncomputable abbrev D (G : SimpleGraph V) : Matrix V V ℚ :=
  Matrix.of fun i j ↦ (G.dist i j : ℚ)

private abbrev tau [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℚ :=
  2 - (G.degree i : ℚ)

/- At a nonroot vertex of a tree, only the penultimate vertex of its root path is closer. -/
private lemma closer_neighbor {V : Type*} (G : SimpleGraph V) (hT : G.IsTree) (root v : V)
    (hne : root ≠ v) : ∃ p : V, G.Adj v p ∧ G.dist root p + 1 = G.dist root v ∧
      ∀ w, G.Adj v w → w ≠ p → G.dist root w = G.dist root v + 1 := by
  have length_eq_dist {x : V} {q : G.Walk root x} (hq : q.IsPath) :
      q.length = G.dist root x := by
    obtain ⟨s, hs, hlen⟩ := hT.connected.exists_path_of_dist root x
    rwa [(hT.existsUnique_path root x).unique hq hs]
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist root v
  have hnonempty : ¬q.Nil := Walk.not_nil_of_ne hne
  refine ⟨q.penultimate, (q.adj_penultimate hnonempty).symm, ?_, ?_⟩
  · rw [← length_eq_dist hq.dropLast, ← hlen]
    exact Walk.length_dropLast_add_one hnonempty
  · intro w hvw hnep
    have hw : w ∉ q.support := fun h ↦ hnep (hT.isAcyclic.eq_penultimate_of_adj_end hq hvw h)
    rw [← length_eq_dist (hq.concat hw hvw), Walk.length_concat, hlen]

/- The Laplacian of distance from the root is `tau`, with a correction of two at the root. -/
private theorem lap_distance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree)
    (root v : V) :
    (G.lapMatrix ℚ *ᵥ (fun j ↦ (G.dist root j : ℚ))) v =
      tau G v - (if root = v then 2 else 0) := by
  rw [G.lapMatrix_mulVec_apply']
  by_cases hr : root = v
  · subst root
    calc
      _ = ∑ _w ∈ G.neighborFinset v, (-1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro w hw
        have hadj := (G.mem_neighborFinset v w).mp hw
        simp [dist_eq_one_iff_adj.mpr hadj]
      _ = _ := by simp [tau]
  · obtain ⟨p, hp, hdist, hfar⟩ := closer_neighbor G hT root v hr
    calc
      _ = ∑ w ∈ G.neighborFinset v, ((if w = p then 2 else 0) - 1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro w hw
        by_cases h : w = p
        · subst w
          rw [ite_eq_left rfl, ← hdist, Nat.cast_add, Nat.cast_one]
          ring
        · rw [ite_eq_right h, hfar w ((G.mem_neighborFinset v w).mp hw) h,
            Nat.cast_add, Nat.cast_one]
          ring
      _ = _ := by simp [Finset.sum_sub_distrib, hp, hr, tau]

/- If each root distance has Laplacian `tau G` minus twice the indicator of the root,
then each row of the distance matrix pairs with `tau G` to give the number of edges. -/
private theorem distance_tau [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree)
    (hlap : ∀ root v : V, (G.lapMatrix ℚ *ᵥ (fun j ↦ (G.dist root j : ℚ))) v =
      tau G v - (if root = v then 2 else 0)) :
    ∀ root : V, (D G *ᵥ tau G) root = (Fintype.card V : ℚ) - 1 := by
  intro root
  let f : V → ℚ := fun j ↦ G.dist root j
  have hstep (i j : V) (hij : G.Adj i j) : (f i - f j) ^ 2 = 1 := by
    dsimp [f]
    rcases hT.dist_eq_dist_add_one_of_adj root hij with h | h <;> rw [h, Nat.cast_add] <;> ring
  calc
    (D G *ᵥ tau G) root = f ⬝ᵥ (G.lapMatrix ℚ *ᵥ f) := by
      change ∑ v, f v * tau G v = ∑ v, f v * ((G.lapMatrix ℚ *ᵥ f) v)
      refine sum_congr rfl fun v _ ↦ ?_
      rw [show ((G.lapMatrix ℚ *ᵥ f) v) = _ from hlap root v]
      by_cases hv : root = v
      · subst v
        simp [f]
      · simp [hv]
    _ = (∑ i : V, ∑ j : V, if G.Adj i j then (f i - f j) ^ 2 else 0) / 2 := by
      simpa only [toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℚ f
    _ = (∑ i : V, (G.degree i : ℚ)) / 2 := by
      refine congrArg (· / 2) (sum_congr rfl fun i _ ↦ ?_)
      rw [G.degree_eq_sum_if_adj]
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · exact hstep i j hij
      · rfl
    _ = (Fintype.card V : ℚ) - 1 := by
      rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, ← hT.card_edgeFinset]
      push_cast
      ring

private theorem inverse_from_lap_distance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hlap : ∀ root v : V, (G.lapMatrix ℚ *ᵥ (fun j ↦ (G.dist root j : ℚ))) v =
      tau G v - (if root = v then 2 else 0))
    (hτ : ∀ root : V, (D G *ᵥ tau G) root = (Fintype.card V : ℚ) - 1) :
    IsUnit (D G) ∧ (D G)⁻¹ = (-(1 / 2) : ℚ) • G.lapMatrix ℚ +
      (2 * ((Fintype.card V : ℚ) - 1))⁻¹ • Matrix.vecMulVec (tau G) (tau G) := by
  let L := G.lapMatrix ℚ
  let m := (Fintype.card V : ℚ) - 1
  have hm : m ≠ 0 := by
    have hn' : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
    dsimp [m]
    linarith
  have hDL (i j : V) : (D G * L) i j = tau G j - (if i = j then 2 else 0) := by
    rw [Matrix.mul_apply_eq_vecMul, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℚ).eq]
    exact hlap i j
  let N := (-(1 / 2) : ℚ) • L + (2 * m)⁻¹ • vecMulVec (tau G) (tau G)
  have hprod : D G * N = 1 := by
    dsimp only [N]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_vecMulVec]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hDL, hτ,
      Matrix.one_apply]
    change -(1 / 2 : ℚ) * (tau G j - (if i = j then 2 else 0)) +
      (2 * m)⁻¹ * (m * tau G j) = if i = j then 1 else 0
    split_ifs <;> field_simp <;> ring
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hprod),
    Matrix.inv_eq_right_inv hprod⟩

end TreeInverse

open TreeInverse in
/-- **Graham–Lovász inverse of a tree distance matrix.** For an unweighted tree with
$n\ge2$ vertices, let $D_{ij}$ be the ordinary graph distance and $L$ its graph Laplacian.
Set $\tau_v=2-\deg(v)$ as a rational number. Then $D$ is invertible over $\mathbb Q$ and
$D^{-1}=-L/2+\tau\tau^{\mathsf T}/(2(n-1))$.

Source: R. B. Bapat, *Squared distance matrix of a weighted tree*, Electronic Journal of Graph
Theory and Applications 7 (2019), no. 2, 301–313 ([DOI](https://doi.org/10.5614/ejgta.2019.7.2.8)),
read in [arXiv:1810.06182v1, Theorem 2(ii), p. 3](https://arxiv.org/pdf/1810.06182v1#page=3).
Bapat gives the ordinary distance inverse for nonzero real edge weights of nonzero total weight
and attributes the unweighted formula to Graham and Lovász on p. 1. The rational formulation
here is derived by taking all weights equal to one. -/
public theorem SimpleGraph.IsTree.inv_distMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    let D := Matrix.of fun i j ↦ (G.dist i j : ℚ)
    let τ := fun i ↦ 2 - (G.degree i : ℚ)
    IsUnit D ∧ D⁻¹ = (-(1 / 2) : ℚ) • G.lapMatrix ℚ +
      (2 * ((Fintype.card V : ℚ) - 1))⁻¹ • Matrix.vecMulVec τ τ := by
  exact inverse_from_lap_distance G hn (lap_distance G hT)
    (distance_tau G hT (lap_distance G hT))
