/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Multiset.Fintype
public import MathlibExt.Combinatorics.Optimization.ConstrainedForest
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Ring.Nat


/-!
# Every `T`-join lies in the `T`-join dominant

In a finite loopless edge-indexed multigraph, when the odd-degree vertices of a multiset of
edges are exactly `T`, every `T`-odd cut meets the multiset in an odd number of edge
occurrences, counting multiplicity, so the edge-multiplicity vector of the multiset lies in
the `T`-join dominant.

Jack Edmonds and Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman",
Mathematical Programming (1973).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open SimpleGraph (EdgeIndexedMultigraph)
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

/-- The multigraph of a multiset of edges, with a separate identity for each occurrence. -/
def multisetGraph {V E : Type*} [DecidableEq E] (M : EdgeIndexedMultigraph V E)
    (J : Multiset E) : EdgeIndexedMultigraph V J where
  ends e := M.ends (e : E)
  loopless e v := M.loopless (e : E) v

/-- The vertices of odd degree in a finite edge-indexed multigraph. -/
noncomputable def oddDegreeVertices {V E : Type*} [Fintype V] [Finite E]
    (M : EdgeIndexedMultigraph V E) : Finset V := by
  classical
  exact Finset.univ.filter fun v => Odd (M.degree v)

/-- A multiset of edges is a `T`-join when its odd-degree vertices are exactly `T`. -/
def IsTJoin {V E : Type*} [Fintype V] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (T : Finset V) (J : Multiset E) : Prop :=
  oddDegreeVertices (multisetGraph M J) = T

/-- A vertex set is `T`-odd when its intersection with `T` has odd cardinality. -/
def IsTOdd {V : Type*} [DecidableEq V] (T S : Finset V) : Prop :=
  Odd (S ∩ T).card

/-- The real edge-multiplicity vector of a multiset of edges. -/
def multiplicityVector {E : Type*} [DecidableEq E] (J : Multiset E) : E → ℝ :=
  fun e => (J.count e : ℝ)

/-- The `T`-join dominant: nonnegative vectors meeting every `T`-odd cut with weight at least one.
Parallel edge identities contribute separately to the cut sum. -/
noncomputable def dominant {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (M : EdgeIndexedMultigraph V E) (T : Finset V) : Set (E → ℝ) := by
  classical
  exact {y | (∀ e, 0 ≤ y e) ∧ ∀ S, IsTOdd T S →
    1 ≤ ∑ e : E, if M.ends e ∈ cutEdges M.underlying S then y e else 0}

/-- Degree as a count of incident edge identities, stated with endpoint membership. -/
private theorem degree_eq_card_filter_mem {V E : Type*} [DecidableEq V] [Fintype E]
    (M : EdgeIndexedMultigraph V E) (v : V) :
    M.degree v = (Finset.univ.filter (fun e => v ∈ M.ends e)).card := by
  classical
  have h := M.filter_inc_card v
  rw [← h]
  congr 1
  exact Finset.filter_congr fun e _ => Iff.rfl

/-- Every indexed edge has two distinct endpoints. -/
private theorem exists_ends_ne {V E : Type*} (M : EdgeIndexedMultigraph V E) (e : E) :
    ∃ u w : V, u ≠ w ∧ M.ends e = s(u, w) := by
  induction h : M.ends e using Sym2.inductionOn with
  | _ u w =>
    refine ⟨u, w, ?_, rfl⟩
    intro huw
    subst w
    exact M.loopless e u h

/-- For distinct vertices, the parity of the endpoints in `S` detects a cut edge. -/
private theorem odd_filter_mem_pair {V : Type*} [DecidableEq V] (S : Finset V) (u w : V)
    (huw : u ≠ w) :
    Odd (S.filter (fun v => v ∈ s(u, w))).card ↔
      ((u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S)) := by
  by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
  · have hset : S.filter (fun v => v ∈ s(u, w)) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Sym2.mem_iff]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (rfl | rfl)
        · exact ⟨hu, Or.inl rfl⟩
        · exact ⟨hw, Or.inr rfl⟩
    rw [hset, Finset.card_pair huw]
    simp [hu, hw]
  · have hset : S.filter (fun v => v ∈ s(u, w)) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
      constructor
      · rintro ⟨hvs, rfl | rfl⟩
        · rfl
        · exact absurd hvs hw
      · rintro rfl
        exact ⟨hu, Or.inl rfl⟩
    rw [hset, Finset.card_singleton]
    simp [hu, hw]
  · have hset : S.filter (fun v => v ∈ s(u, w)) = {w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
      constructor
      · rintro ⟨hvs, rfl | rfl⟩
        · exact absurd hvs hu
        · rfl
      · rintro rfl
        exact ⟨hw, Or.inr rfl⟩
    rw [hset, Finset.card_singleton]
    simp [hu, hw]
  · have hset : S.filter (fun v => v ∈ s(u, w)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, Sym2.mem_iff, iff_false]
      rintro ⟨hvs, rfl | rfl⟩
      · exact hu hvs
      · exact hw hvs
    rw [hset, Finset.card_empty]
    simp [hu, hw]

/-- An indexed edge lies in a cut exactly when its endpoints are separated by the cut. -/
private theorem ends_mem_cutEdges_iff {V E : Type*} [Fintype V] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E)
    (S : Finset V) (e : E) (u w : V) (hends : M.ends e = s(u, w)) :
    M.ends e ∈ cutEdges M.underlying S ↔
      ((u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S)) := by
  classical
  unfold cutEdges
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  have hedge : M.ends e ∈ M.underlying.edgeSet := by
    rw [hends, SimpleGraph.mem_edgeSet]
    exact M.underlying_adj.mpr ⟨e, hends⟩
  constructor
  · rintro ⟨-, a, ha, b, hb, hab⟩
    have hsym : s(u, w) = s(a, b) := by rw [← hends, hab]
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨hedge, u, ha, w, hb, hends⟩
    · exact ⟨hedge, w, ha, u, hb, hends.trans Sym2.eq_swap⟩

/-- Occurrences satisfying a predicate are counted by the filtered multiset. -/
private theorem filter_card_eq_coe_filter_card {E : Type*} [DecidableEq E]
    (J : Multiset E) (p : E → Prop) [DecidablePred p] :
    (J.filter p).card = (Finset.univ.filter fun e' : ↥J => p (e' : E)).card := by
  have hmap : Finset.univ.val.map (fun e' : ↥J => (e' : E)) = J := by simp
  have hcomp : (Finset.univ.filter fun e' : ↥J => p (e' : E))
      = Finset.univ.filter (p ∘ fun e' : ↥J => (e' : E)) :=
    Finset.filter_congr fun e' _ => Iff.rfl
  rw [hcomp]
  have h1 : J.filter p
      = ((Finset.univ.filter (p ∘ fun e' : ↥J => (e' : E))).val.map
        fun e' : ↥J => (e' : E)) := by
    rw [Finset.filter_val]
    conv_lhs => rw [← hmap]
    exact Multiset.filter_map p (fun e' : ↥J => (e' : E)) Finset.univ.val
  rw [h1, Multiset.card_map, Finset.card_def]

open Classical in
/-- **Every `T`-join lies in the `T`-join dominant.** In a finite loopless undirected graph,
possibly with parallel edges, let `T` have even cardinality and let `J` be a multiset of edges
whose odd-degree vertices are exactly `T`. Every `T`-odd cut contains an odd number of edges
of `J`, counting multiplicity, and the edge-multiplicity vector of `J` belongs to the dominant.
Finiteness ensures that degrees and cut sums count all edge occurrences.

Source: Jack Edmonds and Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman",
Mathematical Programming (1973). -/
public theorem tJoin_mem_dominant {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (M : EdgeIndexedMultigraph V E)
    (T : Finset V) (hT : Even T.card) (J : Multiset E) (hJ : IsTJoin M T J) :
    (∀ S, IsTOdd T S → Odd (J.filter fun e =>
      M.ends e ∈ cutEdges M.underlying S).card) ∧
    multiplicityVector J ∈ dominant M T
    := by
  -- The parity argument below uses only `IsTJoin` and `IsTOdd`.
  have _ := hT
  have hJ' : oddDegreeVertices (multisetGraph M J) = T := hJ
  have hmem : ∀ v : V, v ∈ T ↔ Odd ((multisetGraph M J).degree v) := by
    intro v
    rw [← hJ']
    simp only [oddDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart1 : (∀ S, IsTOdd T S → Odd (J.filter fun e =>
      M.ends e ∈ cutEdges M.underlying S).card) := by
    intro S hS
    have hST : Odd (S ∩ T).card := hS
    have hfilter : (S.filter fun v => Odd ((multisetGraph M J).degree v)) = S ∩ T := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, hmem v]
    have hodd_sum : Odd (∑ v ∈ S, (multisetGraph M J).degree v) :=
      (Finset.odd_sum_iff_odd_card_odd (s := S)
        (f := fun v => (multisetGraph M J).degree v)).mpr (by rw [hfilter]; exact hST)
    have hdouble : ∑ v ∈ S, (multisetGraph M J).degree v
        = ∑ e' : ↥J, (S.filter (fun v => v ∈ (multisetGraph M J).ends e')).card := by
      have hdeg : ∀ v : V, (multisetGraph M J).degree v
          = ∑ e' : ↥J, (if v ∈ (multisetGraph M J).ends e' then 1 else 0) := by
        intro v
        rw [degree_eq_card_filter_mem _ v]
        exact Finset.card_filter _ _
      simp_rw [hdeg]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e' _
      exact (Finset.card_filter _ _).symm
    have hodd_inner : Odd
        (∑ e' : ↥J, (S.filter (fun v => v ∈ (multisetGraph M J).ends e')).card) := by
      rw [← hdouble]
      exact hodd_sum
    have hperedge : ∀ e' : ↥J,
        Odd (S.filter (fun v => v ∈ (multisetGraph M J).ends e')).card ↔
        M.ends (e' : E) ∈ cutEdges M.underlying S := by
      intro e'
      obtain ⟨u, w, huw, hends⟩ := exists_ends_ne M (e' : E)
      have hmem2 : ∀ v : V, v ∈ (multisetGraph M J).ends e' ↔ v ∈ s(u, w) := fun v => by
        rw [show (multisetGraph M J).ends e' = s(u, w) from hends]
      simp only [hmem2]
      rw [odd_filter_mem_pair S u w huw]
      exact (ends_mem_cutEdges_iff M S (e' : E) u w hends).symm
    have hfilter_eq : (Finset.univ.filter fun e' : ↥J =>
          Odd (S.filter (fun v => v ∈ (multisetGraph M J).ends e')).card)
        = Finset.univ.filter fun e' : ↥J => M.ends (e' : E) ∈ cutEdges M.underlying S :=
      Finset.filter_congr fun e' _ => hperedge e'
    have h2 : Odd (Finset.univ.filter fun e' : ↥J =>
        M.ends (e' : E) ∈ cutEdges M.underlying S).card := by
      rw [← hfilter_eq]
      exact (Finset.odd_sum_iff_odd_card_odd (s := Finset.univ)
        (f := fun e' : ↥J => (S.filter (fun v => v ∈ (multisetGraph M J).ends e')).card)).mp
        hodd_inner
    rw [filter_card_eq_coe_filter_card J (fun e => M.ends e ∈ cutEdges M.underlying S)]
    exact h2
  refine ⟨hpart1, ?_⟩
  unfold dominant
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · intro e
    exact Nat.cast_nonneg _
  · intro S hS
    have hodd := hpart1 S hS
    have hsum : (∑ e : E, (if M.ends e ∈ cutEdges M.underlying S then multiplicityVector J e
        else 0))
        = (((J.filter (fun e => M.ends e ∈ cutEdges M.underlying S)).card : ℕ) : ℝ) := by
      have hcard : (((J.filter (fun e => M.ends e ∈ cutEdges M.underlying S)).card : ℕ) : ℝ)
          = ∑ e : E, (((J.filter
            (fun e => M.ends e ∈ cutEdges M.underlying S)).count e : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        exact (Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)).symm
      rw [hcard]
      apply Finset.sum_congr rfl
      intro e _
      rw [Multiset.count_filter]
      split_ifs with he
      · simp [multiplicityVector]
      · simp
    rw [hsum]
    have h1 : 1 ≤ (J.filter (fun e => M.ends e ∈ cutEdges M.underlying S)).card := hodd.pos
    exact_mod_cast h1

/-- The odd-degree vertices form an even set, by the multigraph handshake lemma. -/
theorem even_card_oddDegreeVertices {V E : Type*} [Fintype V] [Finite E]
    (M : EdgeIndexedMultigraph V E) : Even (oddDegreeVertices M).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd M.degree).mp M.even_sum_degree

/-- A simple graph viewed as a multigraph indexed by its edges. -/
def simpleGraphAsMultigraph {V : Type*} (H : SimpleGraph V) :
    EdgeIndexedMultigraph V H.edgeSet where
  ends e := e.val
  loopless := by
    intro e v he
    apply H.not_isDiag_of_mem_edgeSet e.property
    rw [he]
    rfl

/-- A parity correction of a spanning tree is a join for the tree's odd-degree vertices. -/
def IsParityCorrection {V E : Type*} [Fintype V] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (H : SimpleGraph V) (J : Multiset E) : Prop :=
  H ≤ M.underlying ∧ H.IsTree ∧
    IsTJoin M (oddDegreeVertices (simpleGraphAsMultigraph H)) J

end MathlibExt.Combinatorics.Optimization.TJoin
