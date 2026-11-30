/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Two-lifts and signings of graphs

A signing of `G` is a Mathlib `SimpleGraph.EdgeLabeling G (Fin 2)`: the label `0` represents
`+1`, and `1` represents `-1`. This indexes signs by undirected edges, without numbering them.
The signed adjacency matrix is the difference of the positive and negative adjacency matrices.
The two-lift has vertices `V × Fin 2`: positive edges stay in a sheet and negative edges switch
sheets. Thus the vertex count doubles for finite `V`. Projection to `V` preserves adjacency and
is a bijection on each neighbor set, so the lift preserves regularity and bipartiteness.

## References

* Bilu and Linial, *Lifts, discrepancy and nearly optimal spectral gap*, §2, arXiv:math/0312022.
* Marcus, Spielman, and Srivastava, *Interlacing families I: bipartite Ramanujan graphs of all
  degrees*, §2.2, arXiv:1304.4132.
-/

@[expose] public section

namespace SimpleGraph.EdgeLabeling

variable {V : Type*} {G : SimpleGraph V} (σ : EdgeLabeling G (Fin 2))

/-- The real signed adjacency matrix of an edge signing. Each edge with label `0` has entry `1`,
each edge with label `1` has entry `-1`, and nonedges have entry `0`. -/
noncomputable def signedAdjMatrix [DecidableRel G.Adj] : Matrix V V ℝ :=
  (σ.labelGraph 0).adjMatrix ℝ - (σ.labelGraph 1).adjMatrix ℝ

/-- The signed adjacency matrix reads the sign of an edge and vanishes on nonedges. -/
theorem signedAdjMatrix_apply [DecidableRel G.Adj] (v w : V) :
    σ.signedAdjMatrix v w = if h : G.Adj v w then (if σ.get v w h = 0 then 1 else -1) else 0 := by
  by_cases h : G.Adj v w
  · by_cases h₀ : σ.get v w h = 0
    · simp [signedAdjMatrix, adjMatrix_apply, labelGraph_adj, h, ← EdgeLabeling.get_eq, h₀]
    · have h₁ := Fin.eq_one_of_ne_zero _ h₀
      simp [signedAdjMatrix, adjMatrix_apply, labelGraph_adj, h, ← EdgeLabeling.get_eq, h₁]
  · simp [signedAdjMatrix, adjMatrix_apply, labelGraph_adj, h]

/-- The two-lift of a signing of `G` has vertices `V × Fin 2`. A positive edge (`0`) gives one
edge in each sheet, while a negative edge (`1`) gives two edges crossing between the sheets. -/
def twoLift : SimpleGraph (V × Fin 2) where
  Adj a b := (σ.labelGraph (if a.2 = b.2 then 0 else 1)).Adj a.1 b.1
  symm.symm a b h := by simpa only [eq_comm (a := b.2) (b := a.2)] using h.symm
  loopless.irrefl _ h := Adj.ne h rfl

instance [DecidableRel G.Adj] : DecidableRel σ.twoLift.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((σ.labelGraph _).Adj _ _))

/-- A pair of lifted vertices is adjacent exactly when its base vertices are adjacent and its
sheets agree for a positive edge or are reversed for a negative edge. -/
theorem twoLift_adj (a b : V × Fin 2) :
    σ.twoLift.Adj a b ↔
      ∃ h : G.Adj a.1 b.1, b.2 = if σ.get a.1 b.1 h = 0 then a.2 else a.2.rev := by
  change (σ.labelGraph (if a.2 = b.2 then 0 else 1)).Adj a.1 b.1 ↔ _
  rw [labelGraph_adj]
  refine exists_congr fun h ↦ ?_
  change σ.get a.1 b.1 h = (if a.2 = b.2 then 0 else 1) ↔ _
  have hrev : b.2 = a.2.rev ↔ a.2 ≠ b.2 := by
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  by_cases hs : σ.get a.1 b.1 h = 0
  · by_cases hab : a.2 = b.2 <;> simp [hs, hab, eq_comm (a := b.2) (b := a.2)]
  · have hs' := Fin.eq_one_of_ne_zero _ hs
    rw [hs', ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hrev]
    by_cases hab : a.2 = b.2 <;> simp [hab]

private def twoLiftNeighborEquiv (a : V × Fin 2) :
    σ.twoLift.neighborSet a ≃ G.neighborSet a.1 where
  toFun b := ⟨b.1.1, ((σ.twoLift_adj a b).mp b.2).1⟩
  invFun w := ⟨(w, if σ.get a.1 w w.2 = 0 then a.2 else a.2.rev),
    (σ.twoLift_adj _ _).mpr ⟨w.2, rfl⟩⟩
  left_inv b := by
    obtain ⟨_, hb⟩ := (σ.twoLift_adj a b).mp b.2
    exact Subtype.ext (Prod.ext rfl hb.symm)
  right_inv _ := rfl

/-- Every vertex of a finite two-lift has the degree of its base vertex. -/
theorem degree_twoLift [Fintype V] [DecidableRel G.Adj] (a : V × Fin 2) :
    σ.twoLift.degree a = G.degree a.1 := by
  simpa only [card_neighborSet_eq_degree] using Fintype.card_congr (σ.twoLiftNeighborEquiv a)

/-- Every two-lift of a finite `d`-regular graph is `d`-regular. -/
theorem isRegularOfDegree_twoLift [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) : σ.twoLift.IsRegularOfDegree d :=
  fun a ↦ (σ.degree_twoLift a).trans (h a.1)

/-- Every two-lift of a bipartite graph is bipartite: color both copies of a vertex alike. -/
theorem isBipartite_twoLift (h : G.IsBipartite) : σ.twoLift.IsBipartite := by
  obtain ⟨c⟩ := h
  exact ⟨Coloring.mk (c ∘ Prod.fst) fun hab ↦ c.valid ((σ.twoLift_adj _ _).mp hab).1⟩

end SimpleGraph.EdgeLabeling
