/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.PathCover
public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
public import MathlibExt.Combinatorics.Matching.EndpointDeletion

/-!
# Source-to-sink path covers of finite DAGs, transitive reductions and matchings

Let `G` be a digraph on a finite vertex type with no directed cycle (`Digraph.IsAcyclic`),
and let `s`, `t` be two vertices. This file studies the covers of all vertices by paths of `G`
from `s` to `t`, the transitive reduction of `G`, and the matching formula for the minimum
number of vertex-disjoint paths covering a transitive DAG.

## Main definitions

* `Digraph.transReduction`: the arcs `a → b` of `G` with no vertex `c` reachable from `a` and
  reaching `b` by walks of positive length.
* `Digraph.IsSTPathCover`: a finite set of paths from `s` to `t` whose entries include every
  vertex.
* `Digraph.minSTPathCoverSize`: the least number of paths in such a cover (`0` if none).
* `Digraph.splitGraph`: the bipartite simple graph on `V ⊕ V` joining `Sum.inl a` to
  `Sum.inr b` exactly for the arcs `a → b`.

## Main results

* `Digraph.transGen_transReduction_iff`: in a finite DAG the transitive reduction has the same
  walks of positive length between any two vertices as `G`.
* `Digraph.exists_isPathBetween_mem_iff`: in a finite DAG a vertex `v` lies on a path from `s`
  to `t` if and only if `s` reaches `v` and `v` reaches `t`.
* `Digraph.exists_isPathBetween_forall_mem`: in a finite DAG, if `s` reaches `t`, every vertex
  of a finite set `c` is reachable from `s` and reaches `t`, and any two vertices of `c` are
  joined by a walk in one direction, then one path from `s` to `t` passes through all of `c`.
* `Digraph.exists_isSTPathCover_iff`: a source-to-sink path cover exists exactly when every
  vertex is reachable from `s` and reaches `t`.
* `Digraph.minSTPathCoverSize_eq_maxAntichainSize`: under that condition the least number of
  paths from `s` to `t` covering all vertices equals the largest number of vertices no two of
  which are joined by a walk (Dilworth's theorem for the reachability order).
* `Digraph.minPathCoverSize_add_matchingNum`: for a transitive DAG `T` on a finite vertex type,
  the least number of vertex-disjoint paths covering all vertices plus the matching number of
  `T.splitGraph` equals the number of vertices.
* `Digraph.maxAntichainSize_transClosure_add_matchingNum`: for a finite DAG, the largest
  number of vertices no two of which are joined by a walk plus the matching number of the
  split graph of the transitive closure equals the number of vertices.

## Conventions

Paths and walks are vertex lists (`Digraph.IsPathBetween`, `Digraph.IsWalkBetween`); the
one-entry list `[v]` is the path from `v` to `v`. Reachability is
`Relation.ReflTransGen G.Adj`, so every vertex reaches itself. The reachability order is the
base order `toPartialOrder (transClosure G)` of `MathlibExt.Combinatorics.Digraph.PathCover`,
in which `x ≤ y` means `x = y` or a walk of positive length from `x` to `y`.

## References

* N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
  R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing",
  PLoS Computational Biology 4(5) (2008) e1000074: Results, section "Haplotype
  reconstruction" (Definition (Read graph), the Proposition, covers of the read graph and the
  statement headed "Dilworth's Theorem"), and Methods, section "Proof of Dilworth's Theorem"
  (the associated bipartite graph and its matchings).
* R. P. Dilworth, "A decomposition theorem for partially ordered sets", Annals of Mathematics
  51 (1950), 161-166.
-/

@[expose] public section

namespace Digraph

open MathlibExt.Combinatorics.Digraph.PathCoverWanted
open MathlibExt.Combinatorics.Matching

variable {V : Type*}

/-! ### Definitions -/

/-- **Transitive reduction of a digraph.** For a digraph `G`, `G.transReduction` is the digraph
on the same vertices whose arcs are the arcs `a → b` of `G` for which there is no vertex `c`
with a walk of positive length from `a` to `c` and a walk of positive length from `c` to `b`
(`Relation.TransGen G.Adj`).

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph), third condition on edges. -/
def transReduction (G : Digraph V) : Digraph V where
  Adj a b := G.Adj a b ∧ ¬ ∃ c, Relation.TransGen G.Adj a c ∧ Relation.TransGen G.Adj c b

/-- **Source-to-sink path cover.** For a digraph `G` and vertices `s`, `t`,
`G.IsSTPathCover s t P` says that every list in the finite set `P` is a path of `G` from `s` to
`t` (`G.IsPathBetween s t`) and that every vertex of `G` is an entry of some list in `P`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(a set of paths from the source to the sink covering all vertices is a cover of the read
graph). -/
def IsSTPathCover (G : Digraph V) (s t : V) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, G.IsPathBetween s t p) ∧ ∀ v, ∃ p ∈ P, v ∈ p

/-- **Minimum source-to-sink path cover size.** For a digraph `G` and vertices `s`, `t`,
`G.minSTPathCoverSize s t` is the least cardinality of a finite set `P` of lists with
`G.IsSTPathCover s t P`. It is the infimum `sInf` of a set of natural numbers, so it is `0`
when no such cover exists.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(minimal covers of the read graph). -/
noncomputable def minSTPathCoverSize (G : Digraph V) (s t : V) : ℕ :=
  sInf {k | ∃ P : Finset (List V), G.IsSTPathCover s t P ∧ P.card = k}

/-- **Split bipartite graph of a digraph.** For a digraph `G` on `V`, `G.splitGraph` is the
simple graph on `V ⊕ V` whose edges join `Sum.inl a` and `Sum.inr b` for the arcs `a → b` of
`G`, and which has no other edges.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(the associated bipartite graph). -/
def splitGraph (G : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := (∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ G.Adj a b) ∨
    (∃ a b, x = Sum.inr b ∧ y = Sum.inl a ∧ G.Adj a b)
  symm := ⟨fun x y h => by
    rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩
    · exact Or.inr ⟨a, b, rfl, rfl, h⟩
    · exact Or.inl ⟨a, b, rfl, rfl, h⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, b, rfl, h, -⟩ | ⟨a, b, rfl, h, -⟩ <;> cases h⟩

/-! ### Basic facts -/

/-- **Arcs of the transitive reduction.** For a digraph `G` and vertices `a`, `b`,
`G.transReduction` has the arc `a → b` exactly when `G` has it and no vertex `c` is reached
from `a` and reaches `b` by walks of positive length.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph). -/
@[simp]
theorem transReduction_adj (G : Digraph V) (a b : V) :
    G.transReduction.Adj a b ↔
      G.Adj a b ∧ ¬ ∃ c, Relation.TransGen G.Adj a c ∧ Relation.TransGen G.Adj c b :=
  Iff.rfl

/-- **Cross edges of the split graph.** For a digraph `G` and vertices `a`, `b`, the vertices
`Sum.inl a` and `Sum.inr b` of `G.splitGraph` are adjacent exactly when `G` has the arc
`a → b`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem". -/
@[simp]
theorem splitGraph_adj_inl_inr (G : Digraph V) (a b : V) :
    G.splitGraph.Adj (Sum.inl a) (Sum.inr b) ↔ G.Adj a b := by
  constructor
  · rintro (⟨a', b', ha, hb, h⟩ | ⟨a', b', ha, -, -⟩)
    · cases ha; cases hb; exact h
    · cases ha
  · exact fun h => Or.inl ⟨a, b, rfl, rfl, h⟩

/-- **Same-side vertices of the split graph.** For a digraph `G` and vertices `a`, `b`, no two
vertices `Sum.inl a`, `Sum.inl b` and no two vertices `Sum.inr a`, `Sum.inr b` of
`G.splitGraph` are adjacent.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(the vertex set is the union of two copies of the irredundant reads). -/
theorem splitGraph_not_adj_same_side (G : Digraph V) (a b : V) :
    ¬ G.splitGraph.Adj (Sum.inl a) (Sum.inl b) ∧ ¬ G.splitGraph.Adj (Sum.inr a) (Sum.inr b) := by
  constructor
  · rintro (⟨a', b', -, hb, -⟩ | ⟨a', b', ha, -, -⟩) <;> first | cases hb | cases ha
  · rintro (⟨a', b', ha, -, -⟩ | ⟨a', b', -, hb, -⟩) <;> first | cases hb | cases ha

/-! ### Walks along lists -/

private theorem reflTransGen_head_of_mem {r : V → V → Prop} :
    ∀ {l : List V} {x y : V}, l.IsChain r → l.head? = some x → y ∈ l →
      Relation.ReflTransGen r x y
  | [], _, _, _, hh, _ => by simp at hh
  | [c], x, y, _, hh, hy => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.mem_singleton] at hy
      rw [← hh, hy]
  | c :: d :: l, x, y, hch, hh, hy => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hch.1 (reflTransGen_head_of_mem hch.2 rfl hy)

private theorem reflTransGen_last_of_mem {r : V → V → Prop} :
    ∀ {l : List V} {x y : V}, l.IsChain r → l.getLast? = some x → y ∈ l →
      Relation.ReflTransGen r y x
  | [], _, _, _, hl, _ => by simp at hl
  | [c], x, y, _, hl, hy => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      simp only [List.mem_singleton] at hy
      rw [hy, hl]
  | c :: d :: l, x, y, hch, hl, hy => by
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Relation.ReflTransGen.head hch.1 (reflTransGen_last_of_mem hch.2 hl (by simp))
      · exact reflTransGen_last_of_mem hch.2 hl hy

/-- Entries of a chain are pairwise joined by a walk in one direction. -/
private theorem comparable_of_mem_of_isChain {r : V → V → Prop} {l : List V}
    (hl : l.IsChain r) {x y : V} (hx : x ∈ l) (hy : y ∈ l) :
    Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x := by
  induction l with
  | nil => simp at hx
  | cons c l ih =>
    have htail : l.IsChain r := hl.tail
    have hhead : ∀ z ∈ c :: l, Relation.ReflTransGen r c z :=
      fun z hz => reflTransGen_head_of_mem hl rfl hz
    have hx0 := hx
    have hy0 := hy
    rcases List.mem_cons.mp hx with rfl | hx₁
    · exact Or.inl (hhead y hy0)
    · rcases List.mem_cons.mp hy with rfl | hy₁
      · exact Or.inr (hhead x hx0)
      · exact ih htail hx₁ hy₁

/-- A list whose consecutive entries are joined by walks refines to a walk through all of its
entries, with the same first and last entries. -/
private theorem exists_isChain_of_isChain_reflTransGen {r : V → V → Prop} :
    ∀ {l : List V}, l.IsChain (Relation.ReflTransGen r) →
      ∃ w : List V, w.IsChain r ∧ (∀ x ∈ l, x ∈ w) ∧ w.head? = l.head? ∧
        w.getLast? = l.getLast?
  | [], _ => ⟨[], List.IsChain.nil, by simp, rfl, rfl⟩
  | [a], _ => ⟨[a], List.isChain_singleton a, by simp, rfl, rfl⟩
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨w, hw, hmem, hhead, hlast⟩ := exists_isChain_of_isChain_reflTransGen h.2
    obtain ⟨m, hm, hmlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h.1
    obtain ⟨wt, rfl⟩ : ∃ wt, w = b :: wt := by
      rcases w with _ | ⟨b', wt⟩
      · simp at hhead
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨wt, by rw [hhead]⟩
    refine ⟨(a :: m) ++ wt, ?_, ?_, by simp, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hm, hw.tail, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a m), hmlast,
        Option.mem_def, Option.some.injEq] at hx
      subst hx
      rcases wt with _ | ⟨y', wt⟩
      · simp at hy
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact (List.isChain_cons_cons.mp hw).1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have := hmem x hx
        rcases List.mem_cons.mp this with rfl | hx'
        · apply List.mem_append_left
          rw [← hmlast]
          exact List.getLast_mem _
        · exact List.mem_append_right _ hx'
    · rcases wt with _ | ⟨y', wt⟩
      · simp only [List.append_nil, List.getLast?_cons_cons] at hlast ⊢
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a m), hmlast]
        simpa using hlast
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y' wt)]
        rw [List.getLast?_cons_cons] at hlast
        exact hlast

/-! ### Transitive reduction -/

/-- **Walks of the transitive reduction.** Let `G` be a digraph on a finite vertex type with no
directed cycle (`G.IsAcyclic`). For all vertices `a`, `b`, there is a walk of positive length
from `a` to `b` in `G.transReduction` if and only if there is one in `G`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (an edge is omitted only when another path joins its endpoints). -/
theorem transGen_transReduction_iff [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {a b : V} :
    Relation.TransGen G.transReduction.Adj a b ↔ Relation.TransGen G.Adj a b := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro h
    exact Relation.TransGen.mono (fun _ _ h => h.1) _ _ h
  · intro h
    let S : V → V → Finset V := fun a b =>
      Finset.univ.filter fun c => Relation.TransGen G.Adj a c ∧ Relation.TransGen G.Adj c b
    suffices key : ∀ n, ∀ a b, Relation.TransGen G.Adj a b → (S a b).card = n →
        Relation.TransGen G.transReduction.Adj a b from key _ a b h rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hab hn
      by_cases hmid : ∃ c, Relation.TransGen G.Adj a c ∧ Relation.TransGen G.Adj c b
      · obtain ⟨c, hac, hcb⟩ := hmid
        have hcS : c ∈ S a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hcb⟩
        have h1 : S a c ⊂ S a b := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨c, hcS, fun hc => hG c (Finset.mem_filter.mp hc).2.2⟩
          · intro d hd
            obtain ⟨-, had, hdc⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, had, hdc.trans hcb⟩
        have h2 : S c b ⊂ S a b := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨c, hcS, fun hc => hG c (Finset.mem_filter.mp hc).2.1⟩
          · intro d hd
            obtain ⟨-, hcd, hdb⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.trans hcd, hdb⟩
        exact (ih _ (hn ▸ Finset.card_lt_card h1) a c hac rfl).trans
          (ih _ (hn ▸ Finset.card_lt_card h2) c b hcb rfl)
      · have hadj : G.Adj a b := by
          cases hab with
          | single h => exact h
          | tail hac hcb => exact absurd ⟨_, hac, Relation.TransGen.single hcb⟩ hmid
        exact Relation.TransGen.single ⟨hadj, hmid⟩

/-- **Reachability in the transitive reduction.** Let `G` be a digraph on a finite vertex type
with no directed cycle. For all vertices `a`, `b`, `a` reaches `b` in `G.transReduction`
(`Relation.ReflTransGen`) if and only if `a` reaches `b` in `G`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph). -/
theorem reflTransGen_transReduction_iff [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {a b : V} :
    Relation.ReflTransGen G.transReduction.Adj a b ↔ Relation.ReflTransGen G.Adj a b := by
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
    transGen_transReduction_iff hG]

/-! ### Paths from the source to the sink -/

/-- **One path through a chain of vertices.** Let `G` be a digraph on a finite vertex type with
no directed cycle, let `s`, `t` be vertices with `s` reaching `t`, and let `c` be a finite set of
vertices each reachable from `s` and reaching `t`, any two of which are joined by a walk in one
direction or the other. Then some path of `G` from `s` to `t` has every vertex of `c` as an
entry.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(Algorithm 2, step 3: the chains are extended to paths from the source to the sink). -/
theorem exists_isPathBetween_forall_mem [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s t : V} (hst : Relation.ReflTransGen G.Adj s t) {c : Finset V}
    (hsc : ∀ x ∈ c, Relation.ReflTransGen G.Adj s x)
    (hct : ∀ x ∈ c, Relation.ReflTransGen G.Adj x t)
    (hc : ∀ x ∈ c, ∀ y ∈ c,
      Relation.ReflTransGen G.Adj x y ∨ Relation.ReflTransGen G.Adj y x) :
    ∃ p, G.IsPathBetween s t p ∧ ∀ x ∈ c, x ∈ p := by
  classical
  have hT := isTransitiveDAG_transClosure G hG
  let c' : Finset V := insert s (insert t c)
  have hs' : ∀ x ∈ c', Relation.ReflTransGen G.Adj s x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Relation.ReflTransGen.refl
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hst
    · exact hsc x hx
  have ht' : ∀ x ∈ c', Relation.ReflTransGen G.Adj x t := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hst
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Relation.ReflTransGen.refl
    · exact hct x hx
  have hcmp : ∀ x ∈ c', ∀ y ∈ c',
      Relation.ReflTransGen G.Adj x y ∨ Relation.ReflTransGen G.Adj y x := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inl (hs' y hy)
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Or.inr (hs' x hx)
    rcases Finset.mem_insert.mp hx' with rfl | hx''
    · exact Or.inr (ht' y hy)
    rcases Finset.mem_insert.mp hy' with rfl | hy''
    · exact Or.inl (ht' x hx)
    exact hc x hx'' y hy''
  have hle : ∀ x y, Relation.ReflTransGen G.Adj x y → (toPartialOrder _ hT).le x y := by
    intro x y h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hchain : @IsChain V (toPartialOrder _ hT).le (c' : Set V) := by
    intro x hx y hy _
    rcases hcmp x hx y hy with h | h
    · exact Or.inl (hle x y h)
    · exact Or.inr (hle y x h)
  obtain ⟨l, -, hch, hne, hl⟩ :=
    isPath_of_isChain (transClosure G) hT ⟨s, Finset.mem_insert_self _ _⟩ hchain
  have hmem : ∀ x, x ∈ l ↔ x ∈ c' := fun x => by
    rw [show c' = l.toFinset from hl.symm, List.mem_toFinset]
  -- consecutive entries are joined by walks of positive length, hence by walks
  have hch' : l.IsChain (Relation.ReflTransGen G.Adj) :=
    List.IsChain.imp (fun _ _ h => Relation.TransGen.to_reflTransGen h) hch
  have hpw : l.Pairwise (Relation.TransGen G.Adj) := by
    have : Trans (transClosure G).Adj (transClosure G).Adj (transClosure G).Adj :=
      ⟨fun h₁ h₂ => Relation.TransGen.trans h₁ h₂⟩
    exact (List.isChain_iff_pairwise.mp hch)
  obtain ⟨w, hw, hwmem, hwh, hwl⟩ := exists_isChain_of_isChain_reflTransGen hch'
  -- the first entry of `l` is `s` and its last entry is `t`
  have hhead : l.head? = some s := by
    rcases l with _ | ⟨h₀, l'⟩
    · exact absurd rfl hne
    · simp only [List.head?_cons, Option.some.injEq]
      by_contra hne'
      have hsl : s ∈ l' := by
        have := (hmem s).mpr (Finset.mem_insert_self _ _)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hne'
        · exact h
      have h1 : Relation.TransGen G.Adj h₀ s := (List.pairwise_cons.mp hpw).1 s hsl
      have h2 : Relation.ReflTransGen G.Adj s h₀ := hs' h₀ ((hmem h₀).mp (by simp))
      exact hG h₀ (h1.trans_left h2)
  have hlast : l.getLast? = some t := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    by_contra hne'
    have htl : t ∈ l := (hmem t).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hsplit := (List.dropLast_append_getLast hne).symm
    have htL : t ∈ l.dropLast := by
      have htl₁ := htl
      rw [hsplit, List.mem_append, List.mem_singleton] at htl₁
      rcases htl₁ with h | h
      · exact h
      · exact absurd h.symm hne'
    have hpw₁ := hpw
    rw [hsplit, List.pairwise_append] at hpw₁
    have h1 : Relation.TransGen G.Adj t (l.getLast hne) :=
      hpw₁.2.2 t htL _ (List.mem_singleton_self _)
    have h2 : Relation.ReflTransGen G.Adj (l.getLast hne) t :=
      ht' _ ((hmem _).mp (List.getLast_mem hne))
    exact hG t (h1.trans_left h2)
  refine ⟨w, ⟨⟨hw, hwh.trans hhead, hwl.trans hlast⟩, hG.nodup_of_isChain hw⟩, ?_⟩
  intro x hx
  exact hwmem x ((hmem x).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-- **Vertices on a path from the source to the sink.** Let `G` be a digraph on a finite vertex
type with no directed cycle, and let `s`, `t`, `v` be vertices. Then `v` is an entry of some path
of `G` from `s` to `t` if and only if `s` reaches `v` and `v` reaches `t`
(`Relation.ReflTransGen G.Adj`).

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Proposition (vertices of the read graph lying on a directed path from the source to the
sink). -/
theorem exists_isPathBetween_mem_iff [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s t v : V} :
    (∃ p, G.IsPathBetween s t p ∧ v ∈ p) ↔
      Relation.ReflTransGen G.Adj s v ∧ Relation.ReflTransGen G.Adj v t := by
  constructor
  · rintro ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hv⟩
    exact ⟨reflTransGen_head_of_mem hch hh hv, reflTransGen_last_of_mem hch hl hv⟩
  · rintro ⟨hsv, hvt⟩
    obtain ⟨p, hp, hmem⟩ := exists_isPathBetween_forall_mem hG (hsv.trans hvt) (c := {v})
      (by simpa using hsv) (by simpa using hvt)
      (fun x hx y hy => by
        rw [Finset.mem_singleton] at hx hy
        subst hx hy
        exact Or.inl Relation.ReflTransGen.refl)
    exact ⟨p, hp, hmem v (Finset.mem_singleton_self v)⟩

/-- **Existence of a source-to-sink path cover.** Let `G` be a digraph on a finite vertex type
with no directed cycle, and let `s`, `t` be vertices. Some finite set of paths from `s` to `t`
covers all vertices (`G.IsSTPathCover s t P`) if and only if every vertex is reachable from `s`
and reaches `t`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(covers of the read graph). -/
theorem exists_isSTPathCover_iff [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {s t : V} :
    (∃ P, G.IsSTPathCover s t P) ↔
      ∀ v, Relation.ReflTransGen G.Adj s v ∧ Relation.ReflTransGen G.Adj v t := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨P, hP, hcov⟩ v
    obtain ⟨p, hpP, hv⟩ := hcov v
    exact (exists_isPathBetween_mem_iff hG).mp ⟨p, hP p hpP, hv⟩
  · intro h
    choose f hf hfv using fun v => (exists_isPathBetween_mem_iff hG (s := s) (t := t)).mpr (h v)
    refine ⟨Finset.univ.image f, ?_, fun v => ⟨f v, Finset.mem_image_of_mem _
      (Finset.mem_univ v), hfv v⟩⟩
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact hf v

/-- **Minimum source-to-sink path cover and Dilworth's theorem.** Let `G` be a digraph on a
finite vertex type with no directed cycle, and let `s`, `t` be vertices such that every vertex
is reachable from `s` and reaches `t`. Then the least number of paths from `s` to `t` covering
all vertices equals the largest number of vertices no two of which are joined by a walk, that
is, the maximum antichain size of the reachability order `toPartialOrder (transClosure G)`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(statement headed "Dilworth's Theorem"), and Methods, section "Proof of Dilworth's Theorem";
R. P. Dilworth, "A decomposition theorem for partially ordered sets", Annals of Mathematics
51 (1950), 161-166. -/
theorem minSTPathCoverSize_eq_maxAntichainSize [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {s t : V} (h : ∀ v, Relation.ReflTransGen G.Adj s v ∧ Relation.ReflTransGen G.Adj v t) :
    G.minSTPathCoverSize s t =
      maxAntichainSize (transClosure G) (isTransitiveDAG_transClosure G hG) := by
  classical
  have hT := isTransitiveDAG_transClosure G hG
  let _ : PartialOrder V := toPartialOrder (transClosure G) hT
  -- the reachability order is `ReflTransGen`
  have hle_iff : ∀ x y : V, x ≤ y ↔ Relation.ReflTransGen G.Adj x y := by
    intro x y
    change x = y ∨ Relation.TransGen G.Adj x y ↔ _
    rw [Relation.reflTransGen_iff_eq_or_transGen, eq_comm]
  -- a cover built from an optimal chain cover
  obtain ⟨C, hC, hCcard⟩ :=
    MathlibExt.Combinatorics.Order.DilworthWanted.exists_isChainCoverFin_card_eq_minChainCoverSize
      (α := V)
  have hdil := MathlibExt.Combinatorics.Order.DilworthWanted.dilworth_decomposition (α := V)
  have hpath : ∀ d ∈ C, ∃ p, G.IsPathBetween s t p ∧ ∀ x ∈ d, x ∈ p := by
    intro d hd
    refine exists_isPathBetween_forall_mem hG (h t).1 (fun x _ => (h x).1) (fun x _ => (h x).2) ?_
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact Or.inl Relation.ReflTransGen.refl
    · rcases hC.1 d hd hx hy hxy with h' | h'
      · exact Or.inl ((hle_iff x y).mp h')
      · exact Or.inr ((hle_iff y x).mp h')
  choose! f hf hfmem using hpath
  have hcover : G.IsSTPathCover s t (C.image f) := by
    refine ⟨fun p hp => ?_, fun v => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      exact hf d hd
    · obtain ⟨d, hd, hvd⟩ := hC.2 v
      exact ⟨f d, Finset.mem_image_of_mem _ hd, hfmem d hd v hvd⟩
  have hne : {k | ∃ P : Finset (List V), G.IsSTPathCover s t P ∧ P.card = k}.Nonempty :=
    ⟨_, C.image f, hcover, rfl⟩
  apply le_antisymm
  · calc G.minSTPathCoverSize s t ≤ (C.image f).card := Nat.sInf_le ⟨_, hcover, rfl⟩
      _ ≤ C.card := Finset.card_image_le
      _ = maxAntichainSize (transClosure G) hT := by
        rw [hCcard]
        exact hdil.symm
  · obtain ⟨P, hP, hPcard⟩ := Nat.sInf_mem hne
    obtain ⟨A, hA, hAcard⟩ :=
      MathlibExt.Combinatorics.Order.DilworthWanted.exists_isAntichain_card_eq_maxAntichainSize
        (α := V)
    change MathlibExt.Combinatorics.Order.DilworthWanted.maxAntichainSize V ≤ _
    rw [← hAcard, minSTPathCoverSize, ← hPcard]
    choose g hgP hgmem using fun a => hP.2 a
    refine Finset.card_le_card_of_injOn g (fun a _ => hgP a) ?_
    intro a ha b hb hab
    by_contra hne'
    have hpa := hP.1 _ (hgP a)
    have hb' : b ∈ g a := hab ▸ hgmem b
    rcases comparable_of_mem_of_isChain hpa.1.1 (hgmem a) hb' with h' | h'
    · exact hA ha hb hne' ((hle_iff a b).mpr h')
    · exact hA hb ha (Ne.symm hne') ((hle_iff b a).mpr h')

/-! ### Matchings of the split graph and vertex-disjoint path covers -/

section Matching

variable [Fintype V] {T : Digraph V}

open Classical in
/-- The edges of a matching of the split graph are counted by the left vertices they cover. -/
private theorem ncard_edgeSet_eq_card_filter (M : T.splitGraph.Subgraph) (hM : M.IsMatching) :
    M.edgeSet.ncard = (Finset.univ.filter fun a => ∃ b, M.Adj (Sum.inl a) (Sum.inr b)).card := by
  let Pairs : Finset (V × V) := Finset.univ.filter fun ab => M.Adj (Sum.inl ab.1) (Sum.inr ab.2)
  have hset : M.edgeSet =
      ((Pairs.image fun ab => s(Sum.inl ab.1, Sum.inr ab.2)) : Set (Sym2 (V ⊕ V))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, Finset.coe_image, Set.mem_image]
      constructor
      · intro hxy
        rcases M.adj_sub hxy with ⟨a, b, rfl, rfl, -⟩ | ⟨a, b, rfl, rfl, -⟩
        · exact ⟨(a, b), by simpa [Pairs] using hxy, rfl⟩
        · refine ⟨(a, b), by simpa [Pairs] using M.adj_symm hxy, ?_⟩
          exact Sym2.eq_swap
      · rintro ⟨⟨a, b⟩, hab, he⟩
        have hab' : M.Adj (Sum.inl a) (Sum.inr b) := by simpa [Pairs] using hab
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab'
        · exact M.adj_symm hab'
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · apply Finset.card_bij (fun ab _ => ab.1)
    · intro ab hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab.2, (Finset.mem_filter.mp hab).2⟩
    · intro ab₁ h₁ ab₂ h₂ he
      have h₁' := (Finset.mem_filter.mp h₁).2
      have h₂' := (Finset.mem_filter.mp h₂).2
      rw [← he] at h₂'
      have := hM.eq_of_adj_left h₁' h₂'
      exact Prod.ext he (Sum.inr_injective this)
    · intro a ha
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intro ab₁ ab₂ he
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Prod.ext (Sum.inl_injective h₁) (Sum.inr_injective h₂)
    · cases h₁

/-- The matching of the split graph given by a relation that is functional in both directions
and contained in the arcs. -/
private def subgraphOfRel (F : V → V → Prop) (hF : ∀ a b, F a b → T.Adj a b) :
    T.splitGraph.Subgraph where
  verts := {x | ∃ a b, F a b ∧ (x = Sum.inl a ∨ x = Sum.inr b)}
  Adj x y := (∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ F a b) ∨
    (∃ a b, x = Sum.inr b ∧ y = Sum.inl a ∧ F a b)
  adj_sub := by
    rintro x y (⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
    · exact Or.inl ⟨a, b, rfl, rfl, hF a b h⟩
    · exact Or.inr ⟨a, b, rfl, rfl, hF a b h⟩
  edge_vert := by
    rintro x y (⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
    · exact ⟨a, b, h, Or.inl rfl⟩
    · exact ⟨a, b, h, Or.inr rfl⟩
  symm := ⟨fun x y h => by
    rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩
    · exact Or.inr ⟨a, b, rfl, rfl, h⟩
    · exact Or.inl ⟨a, b, rfl, rfl, h⟩⟩

omit [Fintype V] in
private theorem subgraphOfRel_adj_inl_inr (F : V → V → Prop) (hF : ∀ a b, F a b → T.Adj a b)
    (a b : V) : (subgraphOfRel F hF).Adj (Sum.inl a) (Sum.inr b) ↔ F a b := by
  constructor
  · rintro (⟨a', b', ha, hb, h⟩ | ⟨a', b', ha, -, -⟩)
    · cases ha; cases hb; exact h
    · cases ha
  · exact fun h => Or.inl ⟨a, b, rfl, rfl, h⟩

omit [Fintype V] in
private theorem subgraphOfRel_isMatching (F : V → V → Prop) (hF : ∀ a b, F a b → T.Adj a b)
    (hr : ∀ a b b', F a b → F a b' → b = b') (hl : ∀ a a' b, F a b → F a' b → a = a') :
    (subgraphOfRel F hF).IsMatching := by
  rintro x ⟨a, b, hab, hx | hx⟩
  · subst hx
    refine ⟨Sum.inr b, Or.inl ⟨a, b, rfl, rfl, hab⟩, ?_⟩
    rintro y (⟨a', b', ha, rfl, h⟩ | ⟨a', b', ha, -, -⟩)
    · cases ha; rw [hr a b b' hab h]
    · cases ha
  · subst hx
    refine ⟨Sum.inl a, Or.inr ⟨a, b, rfl, rfl, hab⟩, ?_⟩
    rintro y (⟨a', b', ha, -, -⟩ | ⟨a', b', hb, rfl, h⟩)
    · cases ha
    · cases hb; rw [hl a a' b hab h]

omit [Fintype V] in
/-- Reachability inside a transitive DAG is equality or an arc. -/
private theorem eq_or_adj_of_reflTransGen (hT : IsTransitiveDAG T) {x y : V}
    (h : Relation.ReflTransGen T.Adj x y) : x = y ∨ T.Adj x y := by
  have : IsTrans V T.Adj := ⟨hT.trans⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact Or.inl h.symm
  · rw [Relation.transGen_eq_self] at h
    exact Or.inr h

open Classical in
/-- From a matching of the split graph, a vertex-disjoint path cover with as many paths as
vertices not matched on the left. -/
private theorem minPathCoverSize_le_of_isMatching (hT : IsTransitiveDAG T)
    (M : T.splitGraph.Subgraph) (hM : M.IsMatching) :
    minPathCoverSize T + M.edgeSet.ncard ≤ Fintype.card V := by
  let _ : PartialOrder V := toPartialOrder T hT
  let F : V → V → Prop := fun a b => M.Adj (Sum.inl a) (Sum.inr b)
  have hFadj : ∀ a b, F a b → T.Adj a b := fun a b h => by
    have := M.adj_sub h
    rwa [splitGraph_adj_inl_inr] at this
  have hr : Relator.RightUnique F := fun a b b' h h' =>
    Sum.inr_injective (hM.eq_of_adj_left h h')
  have hl : Relator.LeftUnique F := fun a a' b h h' =>
    Sum.inl_injective (hM.eq_of_adj_right h h')
  have hl' : Relator.RightUnique (flip F) := fun b a a' h h' => hl h h'
  -- reachability along `F` lies inside the order
  have hFle : ∀ x y, Relation.ReflTransGen F x y → x ≤ y := fun x y h =>
    eq_or_adj_of_reflTransGen hT (Relation.ReflTransGen.mono hFadj _ _ h)
  let E : Finset V := Finset.univ.filter fun y => ∀ z, ¬ F y z
  let D : Finset V := Finset.univ.filter fun y => ∃ z, F y z
  have hED : E.card + D.card = Fintype.card V := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun y => ∀ z, ¬ F y z)
    simpa [E, D, not_forall, not_not] using this
  have hD : M.edgeSet.ncard = D.card := ncard_edgeSet_eq_card_filter M hM
  -- an end has no `F`-successor, so it reaches only itself
  have hend : ∀ y ∈ E, ∀ z, Relation.ReflTransGen F y z → z = y := by
    intro y hy z hyz
    rcases Relation.ReflTransGen.cases_head hyz with h | ⟨w, hyw, -⟩
    · exact h.symm
    · exact absurd hyw ((Finset.mem_filter.mp hy).2 w)
  -- every vertex reaches an end
  have hreach : ∀ x, ∃ y ∈ E, Relation.ReflTransGen F x y := by
    intro x
    let S : Finset V := Finset.univ.filter fun z => Relation.ReflTransGen F x z
    obtain ⟨y, hyS, hymax⟩ := Finset.exists_maximal (s := S)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    have hxy := (Finset.mem_filter.mp hyS).2
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩, hxy⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.tail hz⟩
    have hyz : y ≤ z := Or.inr (hFadj y z hz)
    have hzy : z ≤ y := hymax hzS hyz
    exact hT.irrefl y (hT.trans y z y (hFadj y z hz) (by
      rcases hzy with h | h
      · exact absurd (h ▸ hFadj y z hz) (hT.irrefl y)
      · exact h))
  let cls : V → Finset V := fun y => Finset.univ.filter fun x => Relation.ReflTransGen F x y
  have hP : IsPathCover T (E.image cls) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun a => ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp
      have hne : (cls y).Nonempty :=
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      refine ⟨isPath_of_isChain T hT hne ?_, hne⟩
      intro x hx x' hx' _
      have hx1 := (Finset.mem_filter.mp hx).2
      have hx2 := (Finset.mem_filter.mp hx').2
      rcases Relation.ReflTransGen.total_of_right_unique hl' hx1.swap hx2.swap with h | h
      · exact Or.inr (hFle x' x h.swap)
      · exact Or.inl (hFle x x' h.swap)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hx1 := (Finset.mem_filter.mp hx).2
      have hx2 := (Finset.mem_filter.mp hx').2
      apply hpq
      rcases Relation.ReflTransGen.total_of_right_unique hr hx1 hx2 with h | h
      · rw [hend y hy y' h]
      · rw [hend y' hy' y h]
    · obtain ⟨y, hy, hay⟩ := hreach a
      exact ⟨cls y, Finset.mem_image_of_mem _ hy,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩⟩
  have h1 := minPathCoverSize_le_card T hP
  have h2 : (E.image cls).card ≤ E.card := Finset.card_image_le
  omega

open Classical in
/-- From a vertex-disjoint path cover, a matching of the split graph that covers on the left
every vertex other than the last vertex of its path. -/
private theorem card_le_add_matchingNum_of_isPathCover (hT : IsTransitiveDAG T)
    {P : Finset (Finset V)} (hP : IsPathCover T P) :
    Fintype.card V ≤ P.card + matchingNum T.splitGraph := by
  let _ : PartialOrder V := toPartialOrder T hT
  -- `F a b`: `b` is the next vertex after `a` on the path containing `a`
  let F : V → V → Prop := fun a b =>
    ∃ p ∈ P, a ∈ p ∧ b ∈ p ∧ T.Adj a b ∧ ∀ c ∈ p, T.Adj a c → c = b ∨ T.Adj b c
  have hFadj : ∀ a b, F a b → T.Adj a b := fun a b ⟨_, _, _, _, h, _⟩ => h
  have huniq : ∀ a, ∀ p ∈ P, ∀ q ∈ P, a ∈ p → a ∈ q → p = q := by
    intro a p hp q hq hap haq
    by_contra hpq
    exact Finset.disjoint_left.mp (hP.2.1 p hp q hq hpq) hap haq
  have hcmp : ∀ p ∈ P, ∀ x ∈ p, ∀ y ∈ p, x = y ∨ T.Adj x y ∨ T.Adj y x := by
    intro p hp x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · rcases isChain_of_isPath T hT (hP.1 p hp).1 hx hy hxy with h | h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
  have hr : ∀ a b b', F a b → F a b' → b = b' := by
    rintro a b b' ⟨p, hp, hap, hbp, hab, hmin⟩ ⟨q, hq, haq, hbq, hab', hmin'⟩
    obtain rfl := huniq a p hp q hq hap haq
    rcases hmin b' hbq hab' with h | h
    · exact h.symm
    rcases hmin' b hbp hab with h' | h'
    · exact h'
    · exact absurd (hT.trans _ _ _ h h') (hT.irrefl b)
  have hl : ∀ a a' b, F a b → F a' b → a = a' := by
    rintro a a' b ⟨p, hp, hap, hbp, hab, hmin⟩ ⟨q, hq, haq, hbq, hab', hmin'⟩
    obtain rfl := huniq b p hp q hq hbp hbq
    rcases hcmp p hp a hap a' haq with h | h | h
    · exact h
    · rcases hmin a' haq h with h' | h'
      · exact absurd (h' ▸ hab') (hT.irrefl b)
      · exact absurd (hT.trans _ _ _ h' hab') (hT.irrefl b)
    · rcases hmin' a hap h with h' | h'
      · exact absurd (h' ▸ hab) (hT.irrefl b)
      · exact absurd (hT.trans _ _ _ h' hab) (hT.irrefl b)
  let M := subgraphOfRel F hFadj
  have hM : M.IsMatching := subgraphOfRel_isMatching F hFadj hr hl
  have hcount := ncard_edgeSet_eq_card_filter M hM
  have hle := ncard_le_matchingNum hM
  -- the last vertices of the paths
  let top : Finset V := Finset.univ.filter fun a => ∃ p ∈ P, a ∈ p ∧ ∀ c ∈ p, ¬ T.Adj a c
  let D : Finset V := Finset.univ.filter fun a => ∃ b, M.Adj (Sum.inl a) (Sum.inr b)
  have htop : top.card ≤ P.card := by
    choose! g hgP hgmem _ using fun a (ha : a ∈ top) => (Finset.mem_filter.mp ha).2
    refine Finset.card_le_card_of_injOn g (fun a ha => hgP a ha) ?_
    intro a ha a' ha' hg
    obtain ⟨p, hp, hap, htopa⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨q, hq, haq, htopa'⟩ := (Finset.mem_filter.mp ha').2
    have hpg : p = g a := huniq a p hp (g a) (hgP a ha) hap (hgmem a ha)
    have hqg : q = g a' := huniq a' q hq (g a') (hgP a' ha') haq (hgmem a' ha')
    have hpq : p = q := by rw [hpg, hqg, hg]
    subst hpq
    rcases hcmp p hp a hap a' haq with h | h | h
    · exact h
    · exact absurd h (htopa a' haq)
    · exact absurd h (htopa' a hap)
  have hcover : ∀ a, a ∉ top → a ∈ D := by
    intro a ha
    obtain ⟨p, hp, hap⟩ := hP.2.2 a
    have hnt : ∃ c ∈ p, T.Adj a c := by
      by_contra hnt
      push Not at hnt
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hap, hnt⟩)
    let S : Finset V := p.filter fun c => T.Adj a c
    obtain ⟨c₀, hc₀p, hac₀⟩ := hnt
    obtain ⟨b, hbS, hbmin⟩ := Finset.exists_minimal (s := S)
      ⟨c₀, Finset.mem_filter.mpr ⟨hc₀p, hac₀⟩⟩
    obtain ⟨hbp, hab⟩ := Finset.mem_filter.mp hbS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, ?_⟩
    rw [subgraphOfRel_adj_inl_inr]
    refine ⟨p, hp, hap, hbp, hab, fun c hcp hac => ?_⟩
    rcases hcmp p hp b hbp c hcp with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr h
    · have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hcp, hac⟩
      have := hbmin hcS (Or.inr h)
      rcases this with h' | h'
      · exact Or.inl h'.symm
      · exact absurd (hT.trans _ _ _ h h') (hT.irrefl c)
  have hsplit : Fintype.card V ≤ top.card + D.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ (top ∪ D).card := Finset.card_le_card (fun a _ => by
          by_cases ha : a ∈ top
          · exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ (hcover a ha))
      _ ≤ top.card + D.card := Finset.card_union_le _ _
  have hD : D.card = M.edgeSet.ncard := hcount.symm
  omega

/-- **Matching formula for vertex-disjoint path covers.** Let `T` be a digraph on a finite
vertex type whose arcs are irreflexive and transitive (`IsTransitiveDAG T`). Then the least
number of vertex-disjoint paths covering all vertices (`minPathCoverSize T`) plus the matching
number of the split graph `T.splitGraph` equals the number of vertices.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(a maximal matching in the associated bipartite graph is equivalent to a minimal chain
decomposition). -/
theorem minPathCoverSize_add_matchingNum (T : Digraph V) (hT : IsTransitiveDAG T) :
    minPathCoverSize T + matchingNum T.splitGraph = Fintype.card V := by
  obtain ⟨M, hM⟩ := exists_maximum_matching T.splitGraph
  obtain ⟨P, hP, hPcard⟩ := exists_isPathCover_card_eq_minPathCoverSize T
  have h1 := minPathCoverSize_le_of_isMatching hT M hM.isMatching
  have h2 := card_le_add_matchingNum_of_isPathCover hT hP
  rw [hM.ncard_eq_matchingNum] at h1
  omega

/-- **Width of a finite DAG by matching.** Let `G` be a digraph on a finite vertex type with no
directed cycle. Then the largest number of vertices no two of which are joined by a walk (the
maximum antichain size of the reachability order) plus the matching number of the split graph
of the transitive closure `transClosure G` equals the number of vertices.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(edges of the associated bipartite graph join `r` to `s` when there is a path from `r` to
`s`). -/
theorem maxAntichainSize_transClosure_add_matchingNum (G : Digraph V) (hG : G.IsAcyclic) :
    maxAntichainSize (transClosure G) (isTransitiveDAG_transClosure G hG) +
      matchingNum (transClosure G).splitGraph = Fintype.card V := by
  rw [← minPathCover_eq_maxAntichain]
  exact minPathCoverSize_add_matchingNum _ (isTransitiveDAG_transClosure G hG)

end Matching

end Digraph
