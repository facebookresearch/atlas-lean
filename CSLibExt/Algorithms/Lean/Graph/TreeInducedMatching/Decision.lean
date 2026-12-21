/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching
public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
import Mathlib.Tactic.Tauto

/-!
# The unit-weight decision problem

Encode the original adjacency relation by listing the increasing orientation of each edge.
A sublist is an induced matching in the decision model exactly when its unordered edges have
neither collisions nor extra links. Thus unit weights recover the decision bound, not the
hardness result on unrestricted graphs.
-/

public section

namespace Cslib.Algorithms.Lean.TreeInducedMatching

open Finset SimpleGraph MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def enumEdges := ((List.finRange n).product (List.finRange n)).filter
  (fun (p : Fin n × Fin n) => decide (p.1 < p.2 ∧ G.Adj p.1 p.2))
private def raw (p : Fin n × Fin n) := s(p.1, p.2)
private def code (p : Fin n × Fin n) : ℕ × ℕ := (p.1.val,p.2.val)

private lemma listed {p : Fin n × Fin n} : p ∈ enumEdges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  obtain ⟨x,y⟩ := p; simp [enumEdges]

private lemma enum_nodup : (enumEdges G).Nodup := by
  apply List.Nodup.filter; exact List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)

private lemma raw_inj {p q} (m : p ∈ enumEdges G) (k : q ∈ enumEdges G)
    (e : raw p = raw q) : p = q := by
  have hp := (listed G).mp m; have hq := (listed G).mp k
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Prod.ext a b
  · omega

private lemma raw_surj {e} (m : e ∈ G.edgeFinset) : ∃ p ∈ enumEdges G, raw p = e := by
  induction e using Sym2.ind with | _ x y =>
    have adj : G.Adj x y := mem_edgeFinset.mp m
    rcases lt_or_gt_of_ne adj.ne with lt | gt
    · exact ⟨(x,y),(listed G).mpr ⟨lt,adj⟩,rfl⟩
    · exact ⟨(y,x),(listed G).mpr ⟨gt,adj.symm⟩,Sym2.eq_swap⟩

private def selected (L : List (Fin n × Fin n)) := (L.map raw).toFinset
private lemma in_selected {L : List (Fin n × Fin n)} {e} : e ∈ selected L ↔ ∃ p ∈ L, raw p = e := by
  simp [selected]

private lemma count {L : List (Fin n × Fin n)} (sub : L.Sublist (enumEdges G)) :
    (selected L).card = L.length := by
  have h : (L.map raw).Nodup := (sub.nodup (enum_nodup G)).map_on
    (fun _ a _ b eq => raw_inj G (sub.subset a) (sub.subset b) eq)
  rw [selected,List.toFinset_card_of_nodup h,List.length_map]

private lemma code_inj : Function.Injective (code (n := n)) := fun _ _ eq =>
  Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

-- A pair's natural label is an endpoint of the coded edge precisely in the two indicated cases.
private def endp (x : Fin n) (p : Fin n × Fin n) := x = p.1 ∨ x = p.2
private lemma endp_iff {x : Fin n} {p : Fin n × Fin n} : endp x p ↔ x ∈ raw p := Sym2.mem_iff.symm

/-- **Canonical induced-matching decision instance.** List each original undirected
edge exactly once, in increasing endpoint orientation, and use the supplied cardinality
threshold. This encodes the same edges that the weighted solver scores.

Source: Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5), for the cardinality
objective; the orientation and decision encoding are given here. -/
def decisionInstance (k : ℕ) : MaximumInducedMatchingInstance := (n,(enumEdges G).map code,k)

private def NoOverlap (L : List (Fin n × Fin n)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p ≠ q → ∀ x, endp x p → ¬endp x q
private def NoLink (L : List (Fin n × Fin n)) : Prop :=
  ∀ e ∈ enumEdges G, ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
    ¬ ((endp e.1 p ∧ endp e.2 q) ∨ (endp e.2 p ∧ endp e.1 q))

private theorem on_original {L : List (Fin n × Fin n)} (sub : L.Sublist (enumEdges G)) :
    Induced G.edgeFinset (selected L) ↔ NoOverlap L ∧ NoLink G L := by
  constructor
  · intro h
    have different {p q} (hp : p ∈ L) (hq : q ∈ L) (ne : p ≠ q) {x y : Fin n}
        (xp : endp x p) (yq : endp y q) (touch : x = y ∨ G.Adj x y) : False := by
      have eq := h.2 _ (in_selected.mpr ⟨p,hp,rfl⟩) _ (in_selected.mpr ⟨q,hq,rfl⟩)
        x (endp_iff.mp xp) y (endp_iff.mp yq) (touch.imp_right (fun a => mem_edgeFinset.mpr a))
      exact ne (raw_inj G (sub.subset hp) (sub.subset hq) eq)
    refine ⟨fun _ hp _ hq ne _ xp xq => different hp hq ne xp xq (.inl rfl),?_⟩
    intro e he p hp q hq ne bad; have adj := ((listed G).mp he).2
    rcases bad with ⟨u,v⟩ | ⟨u,v⟩
    · exact different hp hq ne u v (.inr adj)
    · exact different hp hq ne u v (.inr adj.symm)
  · rintro ⟨apart,link⟩; refine ⟨?_,?_⟩
    · intro e he; obtain ⟨p,m,rfl⟩ := in_selected.mp he
      exact mem_edgeFinset.mpr ((listed G).mp (sub.subset m)).2
    · intro e he f hf x hx y hy hit; obtain ⟨p,hp,rfl⟩ := in_selected.mp he
      obtain ⟨q,hq,rfl⟩ := in_selected.mp hf; by_contra ne
      have diff : p ≠ q := fun eq => ne (congrArg raw eq)
      have u := endp_iff.mpr hx; have v := endp_iff.mpr hy
      rcases hit with rfl | edge
      · exact apart _ hp _ hq diff _ u v
      · obtain ⟨z,m,eq⟩ := raw_surj G edge
        rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
        · exact link _ m _ hp _ hq diff (.inl ⟨a ▸ u,b ▸ v⟩)
        · exact link _ m _ hp _ hq diff (.inr ⟨b ▸ u,a ▸ v⟩)

private theorem feasible_iff_list (k : ℕ) : MaximumInducedMatchingFeasible (decisionInstance G k) ↔
    ∃ L, L.Sublist (enumEdges G) ∧ k ≤ L.length ∧ NoOverlap L ∧ NoLink G L := by
  constructor
  · rintro ⟨N,hN,len,a,b⟩
    obtain ⟨L,hL,eq⟩ := List.sublist_map_iff.mp hN; subst N
    refine ⟨L,hL,by simpa [decisionInstance] using len,?_,?_⟩
    · intro p hp q hq ne x u v
      have no := a (code p) (List.mem_map_of_mem hp) (code q) (List.mem_map_of_mem hq)
        (fun e => ne (code_inj e))
      unfold endp at u v; simp only [code,ne_eq,Fin.val_inj] at no
      rcases u with rfl | rfl <;> tauto
    · intro z hz p hp q hq ne; have no := b (code z) (List.mem_map_of_mem hz)
          (code p) (List.mem_map_of_mem hp) (code q) (List.mem_map_of_mem hq)
          (fun e => ne (code_inj e))
      simpa only [endp,code,Fin.val_inj] using no
  · rintro ⟨L,sub,len,a,b⟩
    refine ⟨L.map code,sub.map _,by simpa [decisionInstance] using len,?_,?_⟩
    · intro p hp q hq ne; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      have dis := a x hx y hy (fun e => ne (congrArg code e))
      have l := dis x.1 (Or.inl rfl); have r := dis x.2 (Or.inr rfl)
      simp only [code,ne_eq,Fin.val_inj]; unfold endp at l r; tauto
    · intro z hz p hp q hq ne; obtain ⟨e,m,rfl⟩ := List.mem_map.mp hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      simpa only [code,Fin.val_inj,endp] using b e m x hx y hy (fun h => ne (congrArg code h))

/-- **Unit weights recover the decision threshold.** For a tree and a designated starting
vertex, any returned unit-weight answer has as many edges as its weight, and the encoded
maximum-induced-matching instance is feasible exactly for thresholds no larger than it.

Source: Kloks et al., [§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5), for the
cardinality objective. Its equivalence with the edge-list predicate is proved here. -/
theorem decision_iff (r : Fin n) {c : ℕ} {M} (found : solve G (fun _ => (1 : ℕ)) r = some (c, M))
    (k : ℕ) : M.card = c ∧ (MaximumInducedMatchingFeasible (decisionInstance G k) ↔ k ≤ c) := by
  have spec := solve_spec G (fun _ => (1 : ℕ)) r; rw [found] at spec
  obtain ⟨_,valid,cost,least⟩ := spec; have size : M.card = c := by simpa using cost
  refine ⟨size,?_⟩; rw [feasible_iff_list]; constructor
  · rintro ⟨L,sub,len,h⟩; have ok := (on_original G sub).mpr h
    have upper := least.2 ⟨selected L,ok,rfl⟩
    have sz : (selected L).card ≤ c := by simpa using upper
    rw [count G sub] at sz; exact len.trans sz
  · intro le; let L := (enumEdges G).filter fun p => raw p ∈ M
    have sub : L.Sublist (enumEdges G) := List.filter_sublist ..
    have eq : selected L = M := by
      ext e; rw [in_selected]; constructor
      · rintro ⟨q,m,rfl⟩; exact of_decide_eq_true (List.mem_filter.mp m).2
      · intro m; obtain ⟨q,h,rfl⟩ := raw_surj G (valid.1 m)
        exact ⟨q,List.mem_filter.mpr ⟨h,decide_eq_true m⟩,rfl⟩
    have length := count G sub; rw [eq,size] at length
    exact ⟨L,sub,by omega,(on_original G sub).mp (eq ▸ valid)⟩

end Cslib.Algorithms.Lean.TreeInducedMatching
