/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The edge-space projector of an even unicyclic graph

Deleting one cycle edge leaves a spanning tree. The unsigned incidence matrix therefore has
as many columns as rows. A vector in its left kernel is determined by its value at one vertex,
so the right kernel has dimension at most one. Alternating the signs around the even cycle
produces a nonzero null vector of squared length equal to the number of cycle edges. The
Penrose equations then determine the projector on edge space.
-/

open Matrix SimpleGraph Sym2 Finset

namespace SimpleGraph

/-- **Alternating signs on the successive edges of a trail, zero off the trail.**

Number a walk’s edges starting at zero. Give an edge the sign $(-1)^j$ of its first index $j$,
or zero if it is absent. On a simple cycle every participating edge occurs exactly once.

Source: this signed vector is defined here for the rank-one reformulation of R. Hessert and
S. Mallik, *The inverse of the incidence matrix of a unicyclic graph*, Linear and Multilinear
Algebra 71 (2023), no. 4, 513–527, [DOI](https://doi.org/10.1080/03081087.2022.2035307),
read in [arXiv:2201.02580v1](https://arxiv.org/pdf/2201.02580v1#page=12), Theorem 2.6, (2.2), p. 12.
Their entrywise formula uses edge distances. -/
@[expose] public noncomputable def Walk.alternatingEdgeSign {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : G.edgeSet) : ℝ :=
  if e.val ∈ p.edges then (-1 : ℝ) ^ p.edges.idxOf e.val else 0

namespace Unicyclic

private abbrev M {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val

private def uniqueEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (C : G.Walk v v) : Prop :=
  ∀ {w : V} (q : G.Walk w w), q.IsCycle → q.edges.toFinset = C.edges.toFinset

section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V} {C : G.Walk v v}

/- The bridges are precisely the edges outside the unique cycle. -/
private theorem isBridge_iff_notMem_edges (hC : C.IsCycle) (hu : uniqueEdges C) (e : G.edgeSet) :
    G.IsBridge e.val ↔ e.val ∉ C.edges := by
  rw [isBridge_iff_forall_cycle_notMem e.property]
  refine ⟨fun h ↦ h C hC, ?_⟩
  intro he w q hq heq
  apply he
  rw [← List.mem_toFinset, ← hu q hq, List.mem_toFinset]
  exact heq

/- Deleting any edge of the unique cycle leaves a spanning tree. -/
private theorem isTree_delete_cycle_edge (hG : G.Connected) (hC : C.IsCycle) (hu : uniqueEdges C)
    {e : Sym2 V} (he : e ∈ C.edges) : (G.deleteEdges {e}).IsTree := by
  refine ⟨hG.preconnected.connected_deleteEdges_of_not_isBridge
    (fun hb ↦ hb.notMem_edges_of_isCycle hC he), ?_⟩
  intro w q hq
  have hle : G.deleteEdges {e} ≤ G := deleteEdges_le _
  have h := hu (q.mapLe hle) (hq.mapLe hle)
  rw [Walk.edges_mapLe_eq_edges] at h
  have heq : e ∈ q.edges := by
    rwa [← List.mem_toFinset, h, List.mem_toFinset]
  have hmem := q.edges_subset_edgeSet heq
  simp at hmem

variable [Fintype V] [DecidableRel G.Adj]

/- A finite connected graph with a unique cycle has as many edges as vertices. -/
private theorem edge_card_eq_vert (hG : G.Connected) (hC : C.IsCycle) (hu : uniqueEdges C) :
    Fintype.card G.edgeSet = Fintype.card V := by
  obtain ⟨e, he⟩ := C.edges.exists_mem_of_ne_nil (by simp [hC.not_nil])
  have h := (isTree_delete_cycle_edge hG hC hu he).ncard_edgeSet_add_one
  rwa [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one (C.edges_subset_edgeSet he),
    ← Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card] at h

/- In a finite connected graph with as many edges as vertices, all cycles have the same edges. -/
private theorem uniqueEdges_of_edge_card_eq_vert (hG : G.Connected) (hC : C.IsCycle)
    (hcard : Fintype.card G.edgeSet = Fintype.card V) : uniqueEdges C := by
  have hmem {x y : V} {p : G.Walk x x} {q : G.Walk y y} (hp : p.IsCycle) (hq : q.IsCycle)
      {e : Sym2 V} (he : e ∈ p.edges) : e ∈ q.edges := by
    by_contra hmiss
    have ht : (G.deleteEdges {e}).IsTree := by
      apply isTree_iff_connected_and_card.mpr
      refine ⟨hG.preconnected.connected_deleteEdges_of_not_isBridge
        (fun hb ↦ hb.notMem_edges_of_isCycle hp he), ?_⟩
      rwa [Nat.card_coe_set_eq, edgeSet_deleteEdges,
        Set.ncard_sdiff_singleton_add_one (p.edges_subset_edgeSet he),
        ← Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card]
    exact ht.isAcyclic (q.toDeleteEdge e hmiss) (hq.transfer _)
  intro w q hq
  ext e
  simp only [List.mem_toFinset]
  exact ⟨hmem hq hC, hmem hC hq⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma add_eq_zero_of_mem_ker_transpose {y : V → ℝ}
    (hy : y ∈ LinearMap.ker (M G)ᵀ.mulVecLin) {u v : V} (h : G.Adj u v) : y u + y v = 0 := by
  calc
    y u + y v = ∑ w ∈ ({u, v} : Finset V), G.incMatrix ℝ w s(u, v) * y w := by
      simp [incMatrix_apply', mk'_mem_incidenceSet_iff, h, h.ne]
    _ = ∑ w, G.incMatrix ℝ w s(u, v) * y w := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp [incMatrix_apply', mk'_mem_incidenceSet_iff, hw]
    _ = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨s(u, v), G.mem_edgeSet.mpr h⟩

/- Evaluation at one vertex detects every vector in the left kernel of a connected graph. -/
private theorem finrank_ker_inc_transpose_le_one (hG : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (M G)ᵀ.mulVecLin) ≤ 1 := by
  obtain ⟨r⟩ := hG.nonempty
  let K := LinearMap.ker (M G)ᵀ.mulVecLin
  let ev : K →ₗ[ℝ] ℝ := (LinearMap.proj r).comp K.subtype
  have hinj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have along : ∀ {a b : V}, G.Walk a b → y.val b = 0 → y.val a = 0 := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        intro hb
        simpa [ih hb] using add_eq_zero_of_mem_ker_transpose y.property h
    apply Subtype.ext
    funext v
    exact along (hG v r).some hy
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/- The unoriented incidence matrix of a connected graph has rank at least `|V| - 1`. -/
private theorem rank_inc_ge (hG : G.Connected) : Fintype.card V - 1 ≤ (M G).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (M G)ᵀ.mulVecLin
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi] at h
  have := finrank_ker_inc_transpose_le_one hG
  omega

/- If a connected graph has as many edges as vertices, its incidence kernel has dimension
at most one. -/
private theorem finrank_ker_inc_le_one (hG : G.Connected)
    (hcard : Fintype.card G.edgeSet = Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker (M G).mulVecLin) ≤ 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (M G).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, hcard] at h
  have := rank_inc_ge hG
  omega

end

section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}

/- Prepending a fresh edge gives it coefficient `1` and negates the tail. -/
private theorem z_cons_of_notMem (h : G.Adj u v) (p : G.Walk v w) (hf : s(u, v) ∉ p.edges) :
    Walk.alternatingEdgeSign (.cons h p) =
      Pi.single (⟨s(u, v), h⟩ : G.edgeSet) 1 - Walk.alternatingEdgeSign p := by
  funext e
  by_cases he : e.val = s(u, v)
  · have he' : e = ⟨s(u, v), h⟩ := Subtype.ext he
    subst e
    simp [Walk.alternatingEdgeSign, hf]
  · have he' : e ≠ ⟨s(u, v), h⟩ := fun h' ↦ he (congrArg Subtype.val h')
    by_cases hm : e.val ∈ p.edges <;>
      simp [Walk.alternatingEdgeSign, he, he', hm, List.idxOf_cons_ne _ (Ne.symm he), pow_succ]

variable [DecidableRel G.Adj] [Fintype G.edgeSet]

/- The incidence column of a graph edge is the sum of its two endpoint vectors. -/
private theorem mulVec_single_edge (h : G.Adj u v) :
    M G *ᵥ Pi.single (⟨s(u, v), h⟩ : G.edgeSet) 1 = Pi.single u 1 + Pi.single v 1 := by
  rw [Matrix.mulVec_single_one]
  funext x
  change G.incMatrix ℝ x s(u, v) = (Pi.single u 1 + Pi.single v 1 : V → ℝ) x
  rw [SimpleGraph.incMatrix_apply']
  by_cases hu : x = u <;> by_cases hv : x = v <;>
    simp_all [SimpleGraph.mk'_mem_incidenceSet_iff, h.ne]

/- Alternating signs cancel at internal vertices of a trail, leaving its signed endpoints. -/
private theorem mulVec_z_of_isTrail (p : G.Walk u v) (hp : p.IsTrail) :
    M G *ᵥ Walk.alternatingEdgeSign p = Pi.single u 1 - (-1 : ℝ) ^ p.length • Pi.single v 1 := by
  induction p with
  | @nil a =>
    have hz : Walk.alternatingEdgeSign (.nil : G.Walk a a) = 0 := by
      ext e
      simp [Walk.alternatingEdgeSign]
    simp [hz]
  | cons h p ih =>
    obtain ⟨ht, hf⟩ := (Walk.isTrail_cons h p).mp hp
    rw [z_cons_of_notMem h p hf, Matrix.mulVec_sub, mulVec_single_edge h, ih ht,
      Walk.length_cons, pow_succ, mul_neg_one, neg_smul]
    abel

/- The alternating edge vector of a closed even cycle lies in the incidence kernel. -/
private theorem mulVec_z_of_even_cycle (p : G.Walk v v) (hp : p.IsCycle) (heven : Even p.length) :
    M G *ᵥ Walk.alternatingEdgeSign p = 0 := by
  rw [mulVec_z_of_isTrail p hp.isCircuit.isTrail, heven.neg_one_pow, one_smul, sub_self]

end

section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private theorem square_z {u v : V} (p : G.Walk u v) (e : G.edgeSet) :
    Walk.alternatingEdgeSign p e * Walk.alternatingEdgeSign p e =
      if e.val ∈ p.edges then 1 else 0 := by
  by_cases he : e.val ∈ p.edges
  · simp [Walk.alternatingEdgeSign, he, ← mul_pow]
  · simp [Walk.alternatingEdgeSign, he]

variable [Fintype V] [DecidableRel G.Adj]

private theorem dot_z {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    Walk.alternatingEdgeSign p ⬝ᵥ Walk.alternatingEdgeSign p = (p.length : ℝ) := by
  classical
  let S := Finset.univ.filter (fun e : G.edgeSet ↦ e.val ∈ p.edges)
  let f : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : S.map f = p.edges.toFinset := by
    ext e
    simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun he ↦ ⟨⟨e, p.edges_subset_edgeSet he⟩, he, rfl⟩⟩
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges] at hc
  simp only [dotProduct, square_z, Finset.sum_boole]
  exact_mod_cast hc

end

section

/- When the kernel of `Q` is generated by a nonzero `z`, its row-space projector is the
identity minus the orthogonal projector onto the line through `z`. -/
private theorem moorePenrose_mul_of_corank_one {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (Q : Matrix a b ℝ) (z : b → ℝ) (hz : z ≠ 0) (hQz : Q *ᵥ z = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) ≤ 1) :
    Matrix.moorePenrose Q * Q = 1 - (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z := by
  have hker : Submodule.span ℝ {z} = LinearMap.ker Q.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hQz)
    · rwa [finrank_span_singleton hz]
  let S : Matrix b b ℝ := 1 - Q.moorePenrose * Q
  have hp := Matrix.isMoorePenroseInverse_moorePenrose Q
  have hQS : Q * S = 0 := by
    simp only [S, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp.1, sub_self]
  have hSt : Sᵀ = S := by simp only [S, Matrix.transpose_sub, Matrix.transpose_one, hp.2.2.2]
  have hSz : S *ᵥ z = z := by
    simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hQz,
      Matrix.mulVec_zero, sub_zero]
  have hzS : z ᵥ* S = z := by rw [← Matrix.mulVec_transpose, hSt, hSz]
  have hnorm : z ⬝ᵥ z ≠ 0 := dotProduct_self_eq_zero.not.mpr hz
  have hS : S = (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z := by
    ext i j
    have hcol : S.col j ∈ LinearMap.ker Q.mulVecLin := by
      change Q *ᵥ S.col j = 0
      rw [← Matrix.col_mul_eq_mulVec_col, hQS]
      rfl
    rw [← hker] at hcol
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcol
    have hcoeff : c * (z ⬝ᵥ z) = z j := calc
      _ = z ⬝ᵥ (c • z) := (dotProduct_smul c z z).symm
      _ = (z ᵥ* S) j := by rw [hc]; rfl
      _ = z j := congrFun hzS j
    change S.col j i = (z ⬝ᵥ z)⁻¹ * (z i * z j)
    rw [← hc, ← hcoeff, Pi.smul_apply, smul_eq_mul]
    field_simp
  calc
    _ = 1 - S := by dsimp only [S]; abel
    _ = _ := by rw [hS]

end

/-- **A cycle in a connected graph is unique exactly when the edge and vertex counts agree.**

A cycle is unique as a subgraph if every simple cycle has the same edge set, independent of
its starting vertex or traversal direction. In a finite connected graph with a specified
simple cycle, this is equivalent to having as many edges as vertices.

Source: R. Hessert and S. Mallik, *The inverse of the incidence matrix of a unicyclic graph*,
Linear and Multilinear Algebra 71 (2023), no. 4, 513–527,
[DOI](https://doi.org/10.1080/03081087.2022.2035307), read in
[arXiv:2201.02580v1, p. 2](https://arxiv.org/pdf/2201.02580v1#page=2), state the edge count
for a unicyclic graph. The converse for a specified cycle is proved here. -/
public theorem unique_cycle_edges_iff_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v : V} {C : G.Walk v v}
    (hC : C.IsCycle) :
    (∀ {w : V} (q : G.Walk w w), q.IsCycle → q.edges.toFinset = C.edges.toFinset) ↔
      Fintype.card G.edgeSet = Fintype.card V :=
  ⟨fun hu ↦ edge_card_eq_vert hG hC hu, uniqueEdges_of_edge_card_eq_vert hG hC⟩

/-- **The unsigned incidence edge projector of a connected graph with a unique even cycle.**

Let $C$ be the unique cycle of a finite connected simple graph, of even length $\ell$.
Let $M$ be the unsigned vertex-by-edge incidence matrix, restricted to actual edges.
Set $z_e=0$ off the cycle and alternate $+1,-1$ on its successive edges. Then the
Moore–Penrose inverse satisfies $M^+M=I-zz^T/\ell$. Its diagonal equals $1-1/\ell$ on
cycle edges and one on bridges. The product acts on edges, not on vertices.

Source: R. Hessert and S. Mallik, *The inverse of the incidence matrix of a unicyclic graph*,
Linear and Multilinear Algebra 71 (2023), no. 4, 513–527,
[DOI](https://doi.org/10.1080/03081087.2022.2035307), read in
[arXiv:2201.02580v1](https://arxiv.org/pdf/2201.02580v1#page=12), Theorem 2.6, (2.2), p. 12;
Theorem 2.7 and Corollary 2.8(b), p. 14. The authors give the entries using edge distances.
The alternating-sign outer-product formulation and the bridge equivalence are proved here. -/
public theorem edge_projector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v : V} (C : G.Walk v v)
    (hC : C.IsCycle) (heven : Even C.length)
    (hu : ∀ {w : V} (q : G.Walk w w), q.IsCycle → q.edges.toFinset = C.edges.toFinset) :
    let B := (G.incMatrix ℝ).submatrix id (Subtype.val : G.edgeSet → Sym2 V)
    let P := B.moorePenrose * B
    let s := C.alternatingEdgeSign
    P = 1 - (C.length : ℝ)⁻¹ • vecMulVec s s ∧
      ∀ e : G.edgeSet, P e e = (if e.val ∈ C.edges then 1 - (C.length : ℝ)⁻¹ else 1) ∧
        (P e e = 1 ↔ G.IsBridge e.val) := by
  have hnorm := dot_z C hC.isTrail
  have hlen : 0 < (C.length : ℝ) := by
    exact_mod_cast (show 0 < C.length by have := hC.three_le_length; omega)
  have hnz : C.alternatingEdgeSign ≠ 0 := by
    intro hz
    rw [hz, dotProduct_zero] at hnorm
    exact (ne_of_gt hlen) hnorm.symm
  have hp := moorePenrose_mul_of_corank_one (M G) C.alternatingEdgeSign hnz
    (mulVec_z_of_even_cycle C hC heven) (finrank_ker_inc_le_one hG (edge_card_eq_vert hG hC hu))
  rw [hnorm] at hp
  refine ⟨hp, ?_⟩
  intro e
  have hdiag : ((M G).moorePenrose * M G) e e =
      (if e.val ∈ C.edges then 1 - (C.length : ℝ)⁻¹ else 1) := by
    rw [hp]
    change (1 : Matrix G.edgeSet G.edgeSet ℝ) e e - (C.length : ℝ)⁻¹ *
      (C.alternatingEdgeSign e * C.alternatingEdgeSign e) = _
    rw [one_apply_eq, square_z]
    split_ifs <;> simp
  refine ⟨hdiag, ?_⟩
  change (((M G).moorePenrose * M G) e e = 1) ↔ _
  rw [hdiag, isBridge_iff_notMem_edges hC hu]
  by_cases he : e.val ∈ C.edges <;> simp [he, hlen.ne']

end Unicyclic

end SimpleGraph
