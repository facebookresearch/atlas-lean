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
public import MathlibExt.Combinatorics.SimpleGraph.PathCoverGeneral

/-!
# Source-to-sink path covers of finite DAGs, transitive reductions and matchings

Let `G` be a digraph on a finite vertex type with no directed cycle (`Digraph.IsAcyclic`),
and let `s`, `t` be two vertices. This file studies the covers of all vertices by paths of `G`
from `s` to `t`, the transitive reduction of `G`, and the matching formula for the minimum
number of vertex-disjoint paths covering a transitive DAG, stated for the bipartite double cover
`doubleCover` of `MathlibExt.Combinatorics.SimpleGraph.PathCoverGeneral`.

## Main definitions

* `Digraph.transReduction`: the arcs `a → b` of `G` with no vertex `c` reachable from `a` and
  reaching `b` by walks of positive length.
* `Digraph.IsSTPathCover`: a finite set of paths from `s` to `t` whose entries include every
  vertex.
* `Digraph.minSTPathCoverSize`: the least number of paths in such a cover (`0` if none).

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
  the bipartite double cover `doubleCover T` equals the number of vertices.
* `Digraph.maxAntichainSize_transClosure_add_matchingNum`: for a finite DAG, the largest
  number of vertices no two of which are joined by a walk plus the matching number of the
  double cover of the transitive closure equals the number of vertices.

## Conventions

Paths and walks are vertex lists (`Digraph.IsPathBetween`, `Digraph.IsWalkBetween`); the
one-entry list `[v]` is the path from `v` to `v`. Reachability is
`Relation.ReflTransGen G.Adj`, so every vertex reaches itself. The reachability order is the
base order `toPartialOrder (transClosure G)` of `MathlibExt.Combinatorics.Digraph.PathCover`,
in which `x ≤ y` means `x = y` or a walk of positive length from `x` to `y`. The two matching
formulas are the base results `minPathCover_eq_card_sub_ncard_maximum` and
`width_eq_card_sub_ncard_maximum_transClosure` of
`MathlibExt.Combinatorics.SimpleGraph.PathCoverGeneral`, written as sums with the matching number
`matchingNum` through `IsMaximumMatching.ncard_eq_matchingNum`.

## References

* N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
  R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing",
  PLoS Computational Biology 4(5) (2008) e1000074: Results, section "Haplotype
  reconstruction" (Definition (Read graph), the Proposition, covers of the read graph and the
  statement headed "Dilworth's Theorem"), and Methods, section "Proof of Dilworth's Theorem"
  (the associated bipartite graph and its matchings).
* R. P. Dilworth, "A decomposition theorem for partially ordered sets", Annals of Mathematics
  51 (1950), 161-166.
* D. R. Fulkerson, "Note on Dilworth's decomposition theorem for partially ordered sets",
  Proceedings of the American Mathematical Society 7 (1956), 701-702.
* A. V. Aho, M. R. Garey and J. D. Ullman, "The transitive reduction of a directed graph",
  SIAM Journal on Computing 1(2) (1972), 131-137.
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
Definition (Read graph) (an edge is omitted only when another path joins its endpoints);
A. V. Aho, M. R. Garey and J. D. Ullman, "The transitive reduction of a directed graph", SIAM
Journal on Computing 1(2) (1972), 131-137. -/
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

/-! ### Matchings of the double cover and vertex-disjoint path covers -/

section Matching

open MathlibExt.Combinatorics.SimpleGraph.PathCoverGeneralWanted (doubleCover
  doubleCover_not_adj_inl_inl doubleCover_not_adj_inr_inr minPathCover_eq_card_sub_ncard_maximum
  width_eq_card_sub_ncard_maximum_transClosure)

variable [Fintype V]

open Classical in
/-- A matching of the double cover has at most as many edges as there are vertices: each edge
is the one at its left endpoint. -/
private theorem ncard_edgeSet_le_card_of_isMatching (G : Digraph V)
    {M : (doubleCover G).Subgraph} (hM : M.IsMatching) : M.edgeSet.ncard ≤ Fintype.card V := by
  let f : V → Sym2 (V ⊕ V) := fun a =>
    if h : ∃ b, M.Adj (Sum.inl a) (Sum.inr b) then s(Sum.inl a, Sum.inr h.choose)
    else s(Sum.inl a, Sum.inl a)
  have hf : ∀ a b, M.Adj (Sum.inl a) (Sum.inr b) → f a = s(Sum.inl a, Sum.inr b) := by
    intro a b hab
    have h : ∃ b, M.Adj (Sum.inl a) (Sum.inr b) := ⟨b, hab⟩
    change (if h : ∃ b, M.Adj (Sum.inl a) (Sum.inr b) then s(Sum.inl a, Sum.inr h.choose)
      else s(Sum.inl a, Sum.inl a)) = _
    rw [dite_eq_left h, hM.eq_of_adj_left h.choose_spec hab]
  have hsub : M.edgeSet ⊆ f '' Set.univ := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      rcases x with a | b <;> rcases y with a' | b'
      · exact absurd (M.adj_sub he) (doubleCover_not_adj_inl_inl G a a')
      · exact ⟨a, Set.mem_univ _, hf a b' he⟩
      · exact ⟨a', Set.mem_univ _, (hf a' b (M.adj_symm he)).trans Sym2.eq_swap⟩
      · exact absurd (M.adj_sub he) (doubleCover_not_adj_inr_inr G b b')
  calc M.edgeSet.ncard ≤ (f '' Set.univ).ncard := Set.ncard_le_ncard hsub
    _ ≤ (Set.univ : Set V).ncard := Set.ncard_image_le
    _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Matching formula for vertex-disjoint path covers.** Let `T` be a digraph on a finite
vertex type whose arcs are irreflexive and transitive (`IsTransitiveDAG T`). Then the least
number of vertex-disjoint paths covering all vertices (`minPathCoverSize T`) plus the matching
number of the bipartite double cover `doubleCover T` (two copies of the vertices, the left copy
of `a` joined to the right copy of `b` for each arc `a → b`) equals the number of vertices.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(a maximal matching in the associated bipartite graph is equivalent to a minimal chain
decomposition); D. R. Fulkerson, "Note on Dilworth's decomposition theorem for partially ordered
sets", Proceedings of the American Mathematical Society 7 (1956), 701-702. -/
theorem minPathCoverSize_add_matchingNum (T : Digraph V) (hT : IsTransitiveDAG T) :
    minPathCoverSize T + matchingNum (doubleCover T) = Fintype.card V := by
  obtain ⟨M, hM⟩ := exists_maximum_matching (doubleCover T)
  have h := minPathCover_eq_card_sub_ncard_maximum T (isAcyclic_of_isTransitiveDAG T hT) hM
  have hle := ncard_edgeSet_le_card_of_isMatching T hM.isMatching
  rw [hM.ncard_eq_matchingNum] at h hle
  omega

/-- **Width of a finite DAG by matching.** Let `G` be a digraph on a finite vertex type with no
directed cycle. Then the largest number of vertices no two of which are joined by a walk (the
maximum antichain size of the reachability order) plus the matching number of the bipartite
double cover `doubleCover (transClosure G)` of the transitive closure equals the number of
vertices.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(edges of the associated bipartite graph join `r` to `s` when there is a path from `r` to
`s`); D. R. Fulkerson, "Note on Dilworth's decomposition theorem for partially ordered sets",
Proceedings of the American Mathematical Society 7 (1956), 701-702. -/
theorem maxAntichainSize_transClosure_add_matchingNum (G : Digraph V) (hG : G.IsAcyclic) :
    maxAntichainSize (transClosure G) (isTransitiveDAG_transClosure G hG) +
      matchingNum (doubleCover (transClosure G)) = Fintype.card V := by
  obtain ⟨M, hM⟩ := exists_maximum_matching (doubleCover (transClosure G))
  have h := width_eq_card_sub_ncard_maximum_transClosure G hG hM
  have hle := ncard_edgeSet_le_card_of_isMatching (transClosure G) hM.isMatching
  rw [hM.ncard_eq_matchingNum] at h hle
  omega

end Matching

end Digraph
