/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import MathlibExt.Combinatorics.SimpleGraph.CompleteBipartite
import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence

/-!
# Cycle rank and first Betti numbers of flag complexes

The first rational Betti number of a finite flag complex is the cycle rank of its graph minus
the rank of the triangle boundary matrix.
For every `n : ℕ` with `0 < n`, the clique complex of `balancedFlagGraph n` has first rational
Betti number `flagPairBound n`.

## References

* See also J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
  *Entropy* 24 (2022), 896, Proposition 3, p. 9.
* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, pp. 104–106
  and Propositions 2.6–2.7, p. 109, and §2.2, Theorem 2.44, p. 146. Page numbers here are those
  of that edition.
-/

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Finset Matrix Function

noncomputable section

namespace MathlibExt.Topology.TDA

-- The incidence-rank theorem uses real coefficients; the simplicial matrices use rationals.
private lemma rank_le_of_indep {I J : Type*} [Fintype J] {K L : Type*} [Field K] [Field L]
    (A : Matrix I J K) (B : Matrix I J L)
    (h : ∀ b : Set J, LinearIndepOn K A.col b → LinearIndepOn L B.col b) : A.rank ≤ B.rank := by
  classical
  obtain ⟨b, _, _, hs, hb⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K A.col)
    (Set.empty_subset (Set.univ : Set J))
  rw [Set.image_univ] at hs
  have eqA : Submodule.span K (Set.range A.col) = Submodule.span K (A.col '' b) :=
    le_antisymm (Submodule.span_le.mpr hs) (Submodule.span_mono (Set.image_subset_range ..))
  have := Module.Finite.span_of_finite L (Set.finite_range B.col)
  have leB := Submodule.finrank_mono (Submodule.span_mono (R := L) (Set.image_subset_range B.col b))
  rw [Matrix.rank_eq_finrank_span_cols, eqA, Set.image_eq_range, finrank_span_eq_card hb]
  rw [Matrix.rank_eq_finrank_span_cols]
  rwa [Set.image_eq_range, finrank_span_eq_card (h b hb)] at leB

private lemma rank_real {I J : Type*} [Finite I] [Fintype J] (A : Matrix I J ℚ) :
    (A.map (algebraMap ℚ ℝ)).rank = A.rank := by
  have eqi (b : Set J) : LinearIndepOn ℝ (A.map (algebraMap ℚ ℝ)).col b ↔
      LinearIndepOn ℚ A.col b :=
    linearIndependent_algebraMap_comp_iff (S := ℝ) (v := fun j : b ↦ A.col j.val)
  exact le_antisymm (rank_le_of_indep _ _ fun b ↦ (eqi b).mp)
    (rank_le_of_indep _ _ fun b ↦ (eqi b).mpr)

variable {n : ℕ}

private abbrev face (G : SimpleGraph (Fin n)) (k : ℕ) := facesOfCard (flagFaces G) k
private abbrev OrderedEdge (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

private lemma label_mem (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (k : ℕ) :
    s.map Fin.valEmbedding ∈ face G k ↔ G.IsNClique k s := by
  classical
  simp only [face, facesOfCard, Finset.mem_filter, Finset.card_map, mem_flagFaces_map_val_iff,
    SimpleGraph.isNClique_iff]

private lemma face_rep (G : SimpleGraph (Fin n)) {k : ℕ} (e : face G k) :
    ∃ s : Finset (Fin n), G.IsNClique k s ∧ s.map Fin.valEmbedding = e.val := by
  obtain ⟨s, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e.2).1
  exact ⟨s, (label_mem G s k).mp (he ▸ e.2), he⟩

private def vert (G : SimpleGraph (Fin n)) (i : Fin n) : face G 1 :=
  ⟨({i} : Finset (Fin n)).map Fin.valEmbedding, (label_mem ..).mpr ⟨by simp, by simp⟩⟩

private def verts (G : SimpleGraph (Fin n)) : Fin n ≃ face G 1 := Equiv.ofBijective (vert G) <| by
  constructor
  · intro i j h
    have hh := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
    exact Finset.singleton_injective hh
  · intro v
    obtain ⟨s, h, hs⟩ := face_rep G v
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h.card_eq
    exact ⟨i, Subtype.ext hs⟩

private def edgeFace (G : SimpleGraph (Fin n)) (p : OrderedEdge G) : face G 2 :=
  ⟨({p.val.1, p.val.2} : Finset (Fin n)).map Fin.valEmbedding, (label_mem ..).mpr
    ⟨by simpa [SimpleGraph.isClique_pair, p.2.1.ne] using p.2.2, Finset.card_pair p.2.1.ne⟩⟩

private def edges (G : SimpleGraph (Fin n)) : OrderedEdge G ≃ face G 2 :=
  Equiv.ofBijective (edgeFace G) <| by
    constructor
    · rintro ⟨⟨a, b⟩, hab, _⟩ ⟨⟨c, d⟩, hcd, _⟩ he
      have eqn : ({a, b} : Finset (Fin n)) = {c, d} :=
        Finset.map_injective Fin.valEmbedding (congrArg Subtype.val he)
      have h₁ : a = c ∨ a = d := by
        have hh : a ∈ ({c, d} : Finset _) := eqn ▸ Finset.mem_insert_self ..
        simpa using hh
      have h₂ : b = c ∨ b = d := by
        have hh : b ∈ ({c, d} : Finset _) := by rw [← eqn]; simp
        simpa using hh
      exact Subtype.ext (Prod.ext (by grind) (by grind))
    · intro e
      obtain ⟨a, b, hab, hs⟩ := exists_lt_of_flagEdge e
      have hpair := (mem_flagFaces_map_val_iff G {a, b}).mp
        (hs ▸ (Finset.mem_filter.mp e.2).1)
      have ha : G.Adj a b := (SimpleGraph.isClique_pair.mp (by simpa using hpair)) hab.ne
      exact ⟨⟨(a,b),hab,ha⟩,Subtype.ext hs.symm⟩

private lemma incidence_entry (G : SimpleGraph (Fin n)) (i : Fin n) (p : OrderedEdge G) :
    boundaryMatrix (flagFaces G) 1 (verts G i) (edges G p) =
      (if p.val.2 = i then 1 else 0) - if p.val.1 = i then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab, h⟩ := p
  have hab' : a.val < b.val := hab
  have hv : (verts G i).val = {i.val} := by change ({i} : Finset (Fin n)).map _ = _; simp
  have he : (edges G ⟨(a, b), hab, h⟩).val = {a.val, b.val} := by
    change ({a, b} : Finset (Fin n)).map Fin.valEmbedding = _
    simp
  unfold boundaryMatrix
  rw [hv, he]
  simp [hab'.ne, Finset.erase_insert_of_ne, Finset.filter_insert, Finset.filter_singleton,
    hab', not_lt_of_ge hab'.le, Fin.ext_iff, sub_eq_add_neg]
  split_ifs <;> ring

private lemma rank_boundary_edges (G : SimpleGraph (Fin n)) :
    (boundaryMatrix (flagFaces G) 1).rank + Nat.card G.ConnectedComponent = n := by
  classical
  let s := fun p : OrderedEdge G ↦ p.val.2
  let t := fun p : OrderedEdge G ↦ p.val.1
  have hG : EndpointMapMultigraph.underlyingGraph s t = G := by
    ext a b
    rw [EndpointMapMultigraph.underlyingGraph_adj]
    constructor
    · rintro ⟨_, p, h | h⟩
      · exact h.1 ▸ h.2 ▸ p.2.2.symm
      · exact h.1 ▸ h.2 ▸ p.2.2
    · intro hab
      refine ⟨hab.ne, ?_⟩
      rcases hab.ne.lt_or_gt with hl | hl
      · exact ⟨⟨(a, b), hl, hab⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨(b, a), hl, hab.symm⟩, Or.inl ⟨rfl, rfl⟩⟩
  let B := boundaryMatrix (flagFaces G) 1
  have eqB : (B.submatrix (verts G) (edges G)).map (algebraMap ℚ ℝ) =
      EndpointMapMultigraph.orientedIncidence s t := by
    ext i p
    simp only [Matrix.map_apply, Matrix.submatrix_apply,
      EndpointMapMultigraph.orientedIncidence_apply]
    dsimp only [B, s, t]
    erw [incidence_entry G i p]
    split_ifs <;> norm_num
  have hr := EndpointMapMultigraph.rank_orientedIncidence_add_card_connectedComponent s t
    (fun p ↦ p.2.1.ne.symm)
  rw [hG, ← eqB, rank_real, Matrix.rank_submatrix, Fintype.card_fin] at hr
  exact hr

private def edgeSetEquiv (G : SimpleGraph (Fin n)) : OrderedEdge G ≃ G.edgeSet := Equiv.ofBijective
    (fun p ↦ ⟨s(p.val.1, p.val.2), p.2.2⟩) <| by
  constructor
  · rintro ⟨⟨a, b⟩, hab, _⟩ ⟨⟨c, d⟩, hcd, _⟩ he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab hcd)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with ht | ht
      · exact ⟨⟨(a, b), ht, he⟩, rfl⟩
      · exact ⟨⟨(b, a), ht, he.symm⟩, Subtype.ext Sym2.eq_swap⟩

/-- **First Betti number of a flag complex from its graph and triangle boundaries.**
For a finite simple graph on $n$ vertices, with $e$ edges and $c$ connected components, the
first rational Betti number of the clique complex is $e-n+c-r$, where $r$ is the rank over
$\mathbb Q$ of the oriented boundary matrix from triangles to edges. Isolated vertices count
as components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=115),
online edition, §2.1, pp. 104–106, for simplicial chains and homology as cycles modulo
boundaries, and Proposition 2.7, p. 109, for the component count in degree zero. The stated
formula specializes these facts to rational chains on finite flag complexes. -/
public theorem flagBettiOne_eq_edges_sub_boundaryRank (G : SimpleGraph (Fin n)) :
    flagBettiOne G = (Nat.card G.edgeSet : ℤ) - n + Nat.card G.ConnectedComponent -
      (boundaryMatrix (flagFaces G) 2).rank := by
  have hr := rank_boundary_edges G
  have he : (face G 2).card = Nat.card G.edgeSet := by
    rw [← Nat.card_congr ((edges G).symm.trans (edgeSetEquiv G)), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  unfold flagBettiOne reducedBetti
  simp only [show (2 : ℕ) ≠ 0 by decide, ite_false]
  change ((face G 2).card : ℤ) - (boundaryMatrix (flagFaces G) 1).rank - _ = _
  rw [he]
  omega

/-- **First Betti number of a triangle-free flag complex.** For a triangle-free finite simple
graph on $n$ vertices with $e$ edges and $c$ connected components, the first rational Betti
number of its clique complex is $e-n+c$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=155),
online edition, §2.2, Theorem 2.44, p. 146 (Euler characteristic), and §2.1, Proposition 2.7,
p. 109 (components in degree zero), specialized here to one-dimensional complexes and rational
coefficients. -/
public theorem flagBettiOne_of_cliqueFree_three (G : SimpleGraph (Fin n)) (h : G.CliqueFree 3) :
    flagBettiOne G = (Nat.card G.edgeSet : ℤ) - n + Nat.card G.ConnectedComponent := by
  have ht : IsEmpty (face G 3) := ⟨fun t ↦ by obtain ⟨s, hs, _⟩ := face_rep G t; exact h s hs⟩
  have hB : boundaryMatrix (flagFaces G) 2 = 0 := by ext i j; exact isEmptyElim j
  rw [flagBettiOne_eq_edges_sub_boundaryRank, hB, Matrix.rank_zero, Nat.cast_zero, sub_zero]

open SimpleGraph

private abbrev K (n : ℕ) := completeBipartiteGraph (Fin (n/2)) (Fin ((n+1)/2))
private def relabel (n : ℕ) : K n ≃g balancedFlagGraph n where
  toEquiv := finSumFinEquiv.trans (finCongr (show n/2 + (n+1)/2 = n by omega))
  map_rel_iff' := by
    rintro (i|i) (j|j) <;> simp [K, balancedFlagGraph, completeBipartiteGraph_adj,
      Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt]
private theorem edge_count (n : ℕ) : Nat.card (balancedFlagGraph n).edgeSet = n/2 * ((n+1)/2) := by
  rw [← Nat.card_congr (relabel n).mapEdgeSet, Nat.card_coe_set_eq, Set.ncard_def,
    SimpleGraph.encard_edgeSet_completeBipartiteGraph, ENat.toNat_mul, ENat.toNat_card,
    ENat.toNat_card, Nat.card_fin, Nat.card_fin]
private theorem component {n : ℕ} (hn : 0 < n) :
    Nat.card (balancedFlagGraph n).ConnectedComponent = 1 := by
  by_cases h : n = 1
  · subst n; exact Nat.card_unique
  have : NeZero (n/2) := ⟨by omega⟩
  have : NeZero ((n+1)/2) := ⟨by omega⟩
  exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr
    ((relabel n).connected_iff.mp SimpleGraph.connected_completeBipartiteGraph)
private theorem triangle_free (n : ℕ) : (balancedFlagGraph n).CliqueFree 3 := by
  have h := (CompleteBipartiteGraph.bicoloring (Fin (n/2)) (Fin ((n+1)/2))).comap
    (relabel n).symm.toHom
  exact h.colorable.cliqueFree (by decide)

/-- **First Betti number of the balanced complete bipartite flag complex.** For $n\ge1$, partition
$n$ vertices into parts of sizes $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$ and join every
pair in opposite parts, with no edges inside either part. The first rational Betti number of
the resulting clique complex is $\lfloor n/2\rfloor\lceil n/2\rceil-(n-1)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §2.1, printed pp. 104–106, for the simplicial chain groups and boundary.
The specialization to the balanced bipartite graph and the equality above are proved here.

Source: proved here.
See also J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
*Entropy* 24 (2022), 896, Proposition 3, p. 9. -/
public theorem flagBettiOne_balancedFlagGraph (n : ℕ) (hn : 0 < n) :
    flagBettiOne (balancedFlagGraph n) = flagPairBound n := by
  rw [flagBettiOne_of_cliqueFree_three _ (triangle_free n), edge_count, component hn]
  unfold flagPairBound
  push_cast
  ring

end MathlibExt.Topology.TDA

end
