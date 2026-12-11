/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathlibExt.Topology.TDA.SingleEdgeBirth
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence

/-!
# Cycle rank and first Betti numbers of flag complexes

The first rational Betti number of a finite flag complex is the cycle rank of its graph minus
the rank of the triangle boundary matrix. For the balanced complete bipartite graph this gives
exactly `flagPairBound`, including the graph with a single vertex. Deleting edges indexed by
a row basis of the triangle boundary produces a triangle-free spanning subgraph with at least
the original first Betti number.

## References

* J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
  *TAaCGH Suite for Detecting Cancer—Specific Copy Number Changes Using Topological Signatures*,
  https://doi.org/10.3390/e24070896, *Entropy* 24 (2022), 896, Proposition 3, p. 9.
* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1, pp. 104–106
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
  unfold face facesOfCard
  rw [SimpleGraph.isNClique_iff, Finset.mem_filter, Finset.card_map]
  apply and_congr_left
  intro _
  constructor
  · intro hs
    obtain ⟨t, ht, eqn⟩ := Finset.mem_image.mp hs
    obtain rfl := Finset.map_injective _ eqn
    exact (Finset.mem_filter.mp ht).2
  · intro h
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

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
      obtain ⟨s, h, hs⟩ := face_rep G e
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h.card_eq
      have h' : G.Adj a b := (SimpleGraph.isClique_pair.mp (by simpa using h.isClique)) hab
      rcases hab.lt_or_gt with ht | ht
      · exact ⟨⟨(a, b), ht, h'⟩, Subtype.ext hs⟩
      · refine ⟨⟨(b, a), ht, h'.symm⟩, Subtype.ext ?_⟩
        change ({b, a} : Finset (Fin n)).map _ = _
        rw [Finset.pair_comm]
        exact hs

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

private lemma adj_bal {i j : Fin n} (h : i < j) :
    (balancedFlagGraph n).Adj i j ↔ i.val < n / 2 ∧ n / 2 ≤ j.val := by
  change decide (i.val < n / 2) ≠ decide (j.val < n / 2) ↔ _
  by_cases hi : i.val < n / 2 <;> by_cases hj : j.val < n / 2 <;> simp [hi, hj] <;> omega

private lemma bal_free (n : ℕ) : (balancedFlagGraph n).CliqueFree 3 := by
  apply SimpleGraph.Colorable.cliqueFree (n := 2) _ (by decide)
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin n ↦ if i.val < n / 2 then (0 : Fin 2) else 1) ?_⟩
  intro i j h
  change decide (i.val < n / 2) ≠ decide (j.val < n / 2) at h
  split_ifs <;> simp_all

private def balEdges (n : ℕ) :
    Fin (n / 2) × Fin ((n + 1) / 2) ≃ OrderedEdge (balancedFlagGraph n) where
  toFun z := by
    let i : Fin n := ⟨z.1.val, by have := z.1.isLt; omega⟩
    let j : Fin n := ⟨n / 2 + z.2.val, by have := z.2.isLt; omega⟩
    have hl : i < j := by change z.1.val < n / 2 + z.2.val; have := z.1.isLt; omega
    exact ⟨(i, j), hl, (adj_bal hl).mpr ⟨z.1.isLt, Nat.le_add_right ..⟩⟩
  invFun p := by
    have h := (adj_bal p.2.1).mp p.2.2
    exact (⟨p.val.1.val, h.1⟩, ⟨p.val.2.val - n / 2, by have := p.val.2.isLt; have := h.2; omega⟩)
  left_inv z := Prod.ext rfl (Fin.ext (Nat.add_sub_cancel_left ..))
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
    change n / 2 + (p.val.2.val - n / 2) = p.val.2.val
    have := ((adj_bal p.2.1).mp p.2.2).2
    omega

private lemma bal_component (hn : 0 < n) :
    Nat.card (balancedFlagGraph n).ConnectedComponent = 1 := by
  by_cases h : n = 1
  · subst n
    exact Nat.card_unique
  let G := balancedFlagGraph n
  let a : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨n / 2, by omega⟩
  have ab : G.Adj a b := by
    change decide (0 < n / 2) ≠ decide (n / 2 < n / 2)
    simp [show 0 < n / 2 by omega]
  have cc (v : Fin n) : G.connectedComponentMk v = G.connectedComponentMk a := by
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hv : v.val < n / 2
    · have eb : G.Adj v b := by change decide (v.val < n / 2) ≠ decide (n / 2 < n / 2); simp [hv]
      exact eb.reachable.trans ab.symm.reachable
    · have ea : G.Adj v a := by
        change decide (v.val < n / 2) ≠ decide (0 < n / 2)
        simp [hv, show 0 < n / 2 by omega]
      exact ea.reachable
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun x y ↦ x.ind (fun v ↦ y.ind (fun w ↦ (cc v).trans (cc w).symm))⟩,
    ⟨G.connectedComponentMk a⟩⟩

/-- **First Betti number of the balanced complete bipartite flag complex.** For $n\ge1$, partition
$n$ vertices into parts of sizes $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$ and join every
pair in opposite parts, with no edges inside either part. The first rational Betti number of
the resulting clique complex is $\lfloor n/2\rfloor\lceil n/2\rceil-(n-1)$.

Source: J. Aslam et al., [*TAaCGH Suite*](https://doi.org/10.3390/e24070896), *Entropy* 24
(2022), 896, Proposition 3 and its proof, p. 9, for the attaining balanced bipartite graph and
its Betti number. This equality does not assert the upper bound for arbitrary graphs. -/
public theorem flagBettiOne_balancedFlagGraph (n : ℕ) (hn : 0 < n) :
    flagBettiOne (balancedFlagGraph n) = flagPairBound n := by
  let G := balancedFlagGraph n
  have hcard := Nat.card_congr ((balEdges n).trans (edgeSetEquiv G))
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  rw [flagBettiOne_of_cliqueFree_three _ (bal_free n), ← hcard, bal_component hn]
  unfold flagPairBound
  push_cast
  ring

/-! ### Removing edges that meet every triangle -/

private lemma row_basis {I J : Type*} [Finite I] [Fintype J] (B : Matrix I J ℚ) :
    ∃ b : Set I, b.ncard = B.rank ∧ Set.range B.row ⊆ Submodule.span ℚ (B.row '' b) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨b, _, _, hs, hb⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℚ B.row)
    (Set.empty_subset (Set.univ : Set I))
  rw [Set.image_univ] at hs
  refine ⟨b, ?_, hs⟩
  have he : Submodule.span ℚ (Set.range B.row) = Submodule.span ℚ (B.row '' b) :=
    le_antisymm (Submodule.span_le.mpr hs) (Submodule.span_mono (Set.image_subset_range ..))
  rw [B.rank_eq_finrank_span_row, he, Set.image_eq_range, finrank_span_eq_card hb,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **A triangle-free spanning subgraph preserves or increases the first flag Betti number.**
Every finite simple graph $G$ has a triangle-free subgraph $H$ on the same vertex set whose
first rational flag Betti number is at least that of $G$. The number of edges removed can be
taken to equal the rational rank of the matrix of triangle boundaries of $G$.

Source: J. Aslam et al., [*TAaCGH Suite*](https://doi.org/10.3390/e24070896), *Entropy* 24
(2022), 896, proof of Proposition 3, p. 9, for the reduction to a triangle-free graph without
losing first homology dimension. The exact count of removed edges in terms of rank is the
additional assertion here, not a count of the triangles themselves. -/
public theorem exists_cliqueFree_three_flagBettiOne_ge (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.CliqueFree 3 ∧ flagBettiOne G ≤ flagBettiOne H ∧
      Nat.card H.edgeSet + (boundaryMatrix (flagFaces G) 2).rank = Nat.card G.edgeSet := by
  classical
  let B := boundaryMatrix (flagFaces G) 2
  obtain ⟨b, hb, hs⟩ := row_basis B
  let E := (edges G).symm.trans (edgeSetEquiv G)
  let f (e : face G 2) := (E e).val
  let removed := f '' b
  let H := G.deleteEdges removed
  have hHG := G.deleteEdges_le removed
  have hfree : H.CliqueFree 3 := by
    intro s htri
    let t : face G 3 := ⟨s.map Fin.valEmbedding, (label_mem G s 3).mpr (htri.mono hHG)⟩
    let L := LinearMap.proj t (R := ℚ) (φ := fun _ : face G 3 ↦ ℚ)
    -- If this triangle survived, the coordinate at its column would vanish on every basis row.
    have hz : Submodule.span ℚ (B.row '' b) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      change B e t = 0
      by_contra h
      have hsub := (triangle_boundary_ne_zero_iff e t).mp h
      obtain ⟨p, rfl⟩ := (edges G).surjective e
      change ({p.val.1, p.val.2} : Finset (Fin n)).map _ ⊆ s.map Fin.valEmbedding at hsub
      have hpair := Finset.map_subset_map.mp hsub
      have hH := htri.isClique (hpair (Finset.mem_insert_self ..))
        (hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) p.2.1.ne
      apply (SimpleGraph.deleteEdges_adj.mp hH).2
      refine ⟨(edges G) p, he, ?_⟩
      change ((edgeSetEquiv G) ((edges G).symm ((edges G) p))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    -- It would then vanish on all rows, but the column is nonzero at any edge of the triangle.
    obtain ⟨u, hu, hu2⟩ := Finset.exists_subset_card_eq (s := s) (show 2 ≤ s.card by
      rw [htri.card_eq]; decide)
    let d : face G 2 := ⟨u.map Fin.valEmbedding, (label_mem G u 2).mpr
      ⟨(htri.mono hHG).isClique.subset (Finset.coe_subset.mpr hu), hu2⟩⟩
    have hd : d.val ⊆ t.val := Finset.map_subset_map.mpr hu
    exact (triangle_boundary_ne_zero_iff d t).mpr hd (hz (hs (Set.mem_range_self d)))
  have hcount : Nat.card H.edgeSet + B.rank = Nat.card G.edgeSet := by
    have sub : removed ⊆ G.edgeSet := by rintro _ ⟨e, _, rfl⟩; exact (E e).2
    have hcard := Set.ncard_sdiff_add_ncard_of_subset sub
    have hr : removed.ncard = b.ncard :=
      Set.ncard_image_of_injective b (Subtype.val_injective.comp E.injective)
    rw [hr, hb, ← SimpleGraph.edgeSet_deleteEdges] at hcard
    exact hcard
  refine ⟨H, hHG, hfree, ?_, hcount⟩
  rw [flagBettiOne_eq_edges_sub_boundaryRank, flagBettiOne_of_cliqueFree_three H hfree]
  have hc := Nat.card_le_card_of_surjective _
    (SimpleGraph.ConnectedComponent.surjective_map_ofLE hHG)
  change Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent at hc
  change Nat.card H.edgeSet + (boundaryMatrix (flagFaces G) 2).rank = Nat.card G.edgeSet at hcount
  omega

end MathlibExt.Topology.TDA

end
