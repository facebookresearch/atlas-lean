/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-!
# Acyclic orientations with prescribed indegrees

A subset that cannot receive even its prescribed lower bounds from earlier vertices obstructs
any topological ordering. Conversely, peeling a vertex meeting its lower bound gives such an
ordering; equality of the total demand with the edge count makes every lower bound exact.
-/

@[expose] public section

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V]

/-- On a finite vertex type, the predecessors of `v` for a relation `D` are the vertices `u`
with `D u v`.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §3. -/
noncomputable def arcPredecessors (D : V → V → Prop) (v : V) : Finset V := by
  classical exact univ.filter fun u => D u v

/-- For a relation on a finite vertex type, membership in the predecessor finset of `v` means
there is an arc to `v` from the given vertex.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §3. -/
@[simp] theorem mem_arcPredecessors {D : V → V → Prop} {u v : V} :
    u ∈ arcPredecessors D v ↔ D u v := by classical simp [arcPredecessors]

/-- On a finite simple graph, `D` directs exactly its edges, is acyclic (well-founded on the
finite vertex type), and has exactly `d v` incoming arcs at each vertex `v`.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §3;
the underlying finite graph need not be a phylogenetic network here. -/
def IsIndegreeOrientation (G : SimpleGraph V) (d : V → ℕ) (D : V → V → Prop) : Prop :=
  G.IsOrientation D ∧ WellFounded D ∧ ∀ v, (arcPredecessors D v).card = d v

/-- On a finite simple graph, the nonempty marked set `M` lies on a shore away from `root`.
The deleted edges `C ≤ G` include every edge crossing that shore, and every edge of `C` meets
exactly one marked vertex. No degree bound at marked vertices is imposed here.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Definitions 1–2 (their common separation and edge-incidence clauses). -/
def IsMarkedEdgeCut (G : SimpleGraph V) (root : V) (M : Finset V) (C : SimpleGraph V) : Prop :=
  M.Nonempty ∧ C ≤ G ∧
    (∃ S : Finset V, root ∉ S ∧ M ⊆ S ∧ ∀ v ∈ S, ∀ u ∉ S, G.Adj u v → C.Adj u v) ∧
    ∀ u v, C.Adj u v → (u ∈ M ↔ v ∉ M)

/-- In a finite simple graph with root `root` and desired indegrees `d`, a degree cut separates
nonempty `M` from the root using edges `C ≤ G`, each meeting exactly one vertex of `M`. Every
`v ∈ M` meets at least one but strictly fewer than `d v` deleted edges.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Def. 1. -/
def IsDegreeCut (G : SimpleGraph V) (root : V) (d : V → ℕ) (M : Finset V)
    (C : SimpleGraph V) : Prop :=
  G.IsMarkedEdgeCut root M C ∧
    ∀ v ∈ M, 0 < (arcPredecessors C.Adj v).card ∧ (arcPredecessors C.Adj v).card < d v

private theorem indegree_as_sum (D : V → V → Prop) [DecidableRel D] (v : V) :
    (arcPredecessors D v).card = ∑ u, if D u v then 1 else 0 := by
  rw [Finset.sum_boole]
  exact congrArg Finset.card (Finset.ext fun u => by
    simp only [mem_arcPredecessors, mem_filter, mem_univ, true_and])

/-- For any orientation of a finite decidable simple graph, the degree of each vertex is its
number of incoming edges plus its number of outgoing edges.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §2. -/
theorem IsOrientation.degree_eq_in_add_out {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : V → V → Prop} (h : G.IsOrientation D) (v : V) :
    G.degree v = (arcPredecessors D v).card + (arcPredecessors (fun u w => D w u) v).card := by
  classical
  have eqn : G.neighborFinset v = arcPredecessors (fun u w => G.Adj w u) v := by
    ext u
    simp [G.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, eqn]
  simp only [indegree_as_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases a : G.Adj v u
  · rcases h.2 v u a with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [a, p, q]
  · have p : ¬D v u := fun b => a (h.1 _ _ b)
    have q : ¬D u v := fun b => a (h.1 _ _ b).symm
    simp [a, p, q]

private theorem total_indegree {G : SimpleGraph V} [DecidableRel G.Adj] {D : V → V → Prop}
    (h : G.IsOrientation D) : ∑ v, (arcPredecessors D v).card = G.edgeFinset.card := by
  classical
  let D' := fun u v => D v u
  have hswap : ∑ v, (arcPredecessors D' v).card = ∑ v, (arcPredecessors D v).card := by
    simp only [indegree_as_sum, D']
    exact Finset.sum_comm
  have hdeg (v : V) : G.degree v = (arcPredecessors D v).card + (arcPredecessors D' v).card :=
    h.degree_eq_in_add_out v
  have hh := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hh
  rw [Finset.sum_add_distrib, hswap] at hh
  omega

/-- In a marked edge cut of a finite simple graph, each deleted edge has exactly one marked
endpoint, so summing cut degrees over the marked set gives the number of deleted edges.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Definition 1; the incidence count is derived here. -/
theorem IsMarkedEdgeCut.sum_cut_degrees {G C : SimpleGraph V} {root : V} {M : Finset V}
    (h : G.IsMarkedEdgeCut root M C) :
    ∑ v ∈ M, (arcPredecessors C.Adj v).card = C.edgeSet.ncard := by
  classical
  let D u v := C.Adj u v ∧ v ∈ M
  have ho : C.IsOrientation D := by
    refine ⟨fun _ _ p => p.1, ?_⟩
    intro u v a
    have e := h.2.2.2 u v a
    by_cases hv : v ∈ M
    · exact Or.inl ⟨⟨a, hv⟩, fun rev => e.mp rev.2 hv⟩
    · exact Or.inr ⟨⟨a.symm, e.mpr hv⟩, fun fwd => hv fwd.2⟩
  have deg (v) : arcPredecessors D v = if v ∈ M then arcPredecessors C.Adj v else ∅ := by
    ext u
    by_cases hv : v ∈ M <;> simp [D, hv]
  rw [← C.coe_edgeFinset, Set.ncard_coe_finset, ← total_indegree ho]
  simp [deg, apply_ite Finset.card]
/-- For a finite simple graph, two acyclic orientations prescribing the same indegrees at
every vertex direct every edge the same way.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Theorem 2; the uniqueness argument applies to any finite simple graph. -/
theorem IsIndegreeOrientation.unique {G : SimpleGraph V} {d : V → ℕ} {D T : V → V → Prop}
    (h : G.IsIndegreeOrientation d D) (k : G.IsIndegreeOrientation d T) : D = T := by
  classical
  have eqP (v : V) : arcPredecessors D v = arcPredecessors T v := by
    induction v using h.2.1.induction with
    | h v ih =>
      apply eq_of_subset_of_card_le _ (by simp only [h.2.2, k.2.2, le_refl])
      intro u hu
      have huv := mem_arcPredecessors.mp hu
      have a := h.1.1 _ _ huv
      rcases k.1.2 _ _ a with q | q
      · exact mem_arcPredecessors.mpr q.1
      · have hv : v ∈ arcPredecessors T u := mem_arcPredecessors.mpr q.1
        rw [← ih u huv] at hv
        rcases h.1.2 _ _ a with z | z
        · exact False.elim (z.2 (mem_arcPredecessors.mp hv))
        · exact False.elim (z.2 huv)
  funext u v
  apply propext
  simpa only [mem_arcPredecessors] using
    (show u ∈ arcPredecessors D v ↔ u ∈ arcPredecessors T v by rw [eqP])

private noncomputable def exterior (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical exact univ.filter fun u => G.Adj u v ∧ u ∉ S

@[simp] private theorem mem_exterior {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ exterior G S v ↔ G.Adj u v ∧ u ∉ S := by classical simp [exterior]

private def Peelable (G : SimpleGraph V) (d : V → ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, d v ≤ (exterior G S v).card

private theorem peelable_of_orientation {G : SimpleGraph V} {d : V → ℕ} {D : V → V → Prop}
    (h : G.IsIndegreeOrientation d D) : Peelable G d := by
  intro S hs
  obtain ⟨v, hv, hm⟩ := h.2.1.has_min (S : Set V) hs
  refine ⟨v, hv, (h.2.2 v) ▸ card_le_card ?_⟩
  intro u hu
  have arc := mem_arcPredecessors.mp hu
  exact mem_exterior.mpr ⟨h.1.1 u v arc, fun hS => hm u hS arc⟩

private theorem peel_ranks {G : SimpleGraph V} {d : V → ℕ} (h : Peelable G d) (S : Finset V) :
    ∃ f : V → ℕ, (∀ v, f v = 0 ↔ v ∉ S) ∧ (S : Set V).InjOn f ∧
      ∀ v ∈ S, d v ≤ (arcPredecessors (fun u w => G.Adj u w ∧ f u < f w) v).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hd⟩ := h S hS
    obtain ⟨f, hz, hinj, hdeg⟩ := ih (S.erase v) (erase_ssubset hv)
    let g x := if x ∈ S then f x + 1 else 0
    have fv : f v = 0 := (hz v).2 (notMem_erase _ _)
    refine ⟨g, fun x => by simp [g], ?_, ?_⟩
    · intro x hx y hy hxy
      have he : f x = f y := by simpa [g, show x ∈ S from hx, show y ∈ S from hy] using hxy
      by_cases hxv : x = v
      · subst x
        have : y ∉ S.erase v := (hz y).1 (he ▸ fv)
        by_contra hne
        exact this (mem_erase.mpr ⟨Ne.symm hne, hy⟩)
      · by_cases hyv : y = v
        · subst y
          exact False.elim ((hz x).1 (he.trans fv) (mem_erase.mpr ⟨hxv, hx⟩))
        · exact hinj (mem_erase.mpr ⟨hxv, hx⟩) (mem_erase.mpr ⟨hyv, hy⟩) he
    · intro x hx
      by_cases hxv : x = v
      · subst x
        apply hd.trans (card_le_card ?_)
        intro u hu
        obtain ⟨a, hu⟩ := mem_exterior.mp hu
        exact mem_arcPredecessors.mpr ⟨a, by simp [g, hu, hv]⟩
      · apply (hdeg x (mem_erase.mpr ⟨hxv, hx⟩)).trans (card_le_card ?_)
        intro u hu
        obtain ⟨a, lt⟩ := mem_arcPredecessors.mp hu
        exact mem_arcPredecessors.mpr ⟨a, by by_cases hu : u ∈ S <;> simp [g, hx, hu, lt]⟩

private theorem exists_of_peelable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ}
    (h : Peelable G d) (total : ∑ v, d v = G.edgeFinset.card) :
    ∃ D, G.IsIndegreeOrientation d D := by
  classical
  obtain ⟨f, _, hinj, hdeg⟩ := peel_ranks h univ
  let D u v := G.Adj u v ∧ f u < f v
  have ho : G.IsOrientation D := by
    refine ⟨fun _ _ h => h.1, ?_⟩
    intro u v a
    have ne : f u ≠ f v := fun e => a.ne (hinj (mem_univ _) (mem_univ _) e)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl ⟨⟨a, lt⟩, fun k => (not_lt_of_gt lt) k.2⟩
    · exact Or.inr ⟨⟨a.symm, gt⟩, fun k => (not_lt_of_gt gt) k.2⟩
  refine ⟨D, ho, Subrelation.wf (fun {_ _} h => h.2) (measure f).wf, ?_⟩
  have le (v : V) : d v ≤ (arcPredecessors D v).card := hdeg v (mem_univ _)
  intro v
  apply le_antisymm _ (le v)
  by_contra! lt
  have hh := Finset.sum_lt_sum (fun w (_ : w ∈ (univ : Finset V)) => le w) ⟨v, mem_univ _, lt⟩
  rw [total, total_indegree ho] at hh
  exact (lt_irrefl _ hh)

private theorem cut_not_peelable {G : SimpleGraph V} {root : V} {d : V → ℕ} {M : Finset V}
    {C : SimpleGraph V} (h : G.IsDegreeCut root d M C) (hp : Peelable G d)
    (pos : ∀ v ≠ root, 0 < d v) : False := by
  classical
  obtain ⟨⟨nonempty, _, ⟨S, hr, sub, cross⟩, inc⟩, deg⟩ := h
  obtain ⟨v, hv, hdeg⟩ := hp S (nonempty.mono sub)
  have vpos := pos v (fun e => hr (e ▸ hv))
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (vpos.trans_le hdeg)
  obtain ⟨a, huS⟩ := mem_exterior.mp hu
  have hmark : v ∈ M := by
    by_contra hvm
    exact huS (sub ((inc _ _ (cross v hv u huS a)).2 hvm))
  have hsub : exterior G S v ⊆ arcPredecessors C.Adj v := by
    intro w hw
    exact mem_arcPredecessors.mpr (cross v hv w (mem_exterior.mp hw).2 (mem_exterior.mp hw).1)
  exact (not_lt_of_ge (hdeg.trans (card_le_card hsub))) (deg v hmark).2

private theorem crossing_exists {G : SimpleGraph V} (conn : G.Preconnected) {S : Finset V}
    {r v : V} (hr : r ∉ S) (hv : v ∈ S) : ∃ x ∈ S, (exterior G S x).Nonempty := by
  classical
  by_contra! h
  have stay (w : V) (p : Relation.ReflTransGen G.Adj r w) : w ∉ S := by
    induction p with
    | refl => exact hr
    | tail _ a ih =>
      intro hw
      have he := h _ hw
      exact (Finset.notMem_empty _ (he ▸ mem_exterior.mpr ⟨a, ih⟩))
  exact stay v ((G.reachable_iff_reflTransGen r v).mp (conn r v)) hv

private theorem peelable_of_no_cut {G : SimpleGraph V} (conn : G.Preconnected) {root : V}
    {d : V → ℕ} (zero : d root = 0) (no : ¬∃ M C, G.IsDegreeCut root d M C) : Peelable G d := by
  classical
  intro S hS
  by_contra! stuck
  have hr : root ∉ S := fun mem => (Nat.not_lt_zero _) (zero ▸ stuck root mem)
  obtain ⟨v, hv⟩ := hS
  obtain ⟨w, hw, he⟩ := crossing_exists conn hr hv
  let M := S.filter fun x => (exterior G S x).Nonempty
  let C : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
    symm := ⟨fun u v ⟨a, b⟩ => ⟨a.symm, by tauto⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have mark {u : V} : u ∈ M ↔ u ∈ S ∧ (exterior G S u).Nonempty := mem_filter
  have endpoint {u v : V} (hu : u ∈ S) (hv : v ∉ S) (a : G.Adj v u) : u ∈ M :=
    mark.mpr ⟨hu, v, mem_exterior.mpr ⟨a, hv⟩⟩
  apply no
  refine ⟨M, C, ⟨⟨w, mark.mpr ⟨hw, he⟩⟩, fun _ _ h => h.1,
    ⟨S, hr, fun _ h => (mark.mp h).1, fun _ hv _ hu a => ⟨a, by tauto⟩⟩, ?_⟩, ?_⟩
  · intro u v ⟨a, b⟩
    by_cases hu : u ∈ S
    · have hv := b.mp hu
      exact iff_of_true (endpoint hu hv a.symm) (fun hh => hv (mark.mp hh).1)
    · have hv : v ∈ S := by tauto
      exact iff_of_false (fun hh => hu (mark.mp hh).1) (not_not.mpr (endpoint hv hu a))
  · intro v hvm
    obtain ⟨hvs, ext⟩ := mark.mp hvm
    have eqn : arcPredecessors C.Adj v = exterior G S v := by
      ext u
      simp only [mem_arcPredecessors, mem_exterior]
      change (G.Adj u v ∧ (u ∈ S ↔ v ∉ S)) ↔ _
      simp [hvs]
    rw [eqn]
    exact ⟨card_pos.mpr ext, stuck v hvs⟩

/-- In a finite connected simple graph, prescribe zero indegree at `root` and a positive
indegree at every other vertex. There is an acyclic orientation with exactly those indegrees
if and only if there is no degree cut and their sum equals the number of edges. When it exists,
the oriented edge relation is unique, not merely unique up to isomorphism.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Theorems 1–2; the proof here works on any finite connected simple graph. -/
theorem existsUnique_indegreeOrientation_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Preconnected) (root : V) (d : V → ℕ) (zero : d root = 0)
    (pos : ∀ v ≠ root, 0 < d v) :
    (∃! D, G.IsIndegreeOrientation d D) ↔
      (¬∃ M C, G.IsDegreeCut root d M C) ∧ ∑ v, d v = G.edgeFinset.card := by
  constructor
  · rintro ⟨D, h, _⟩
    exact ⟨fun ⟨_, _, cut⟩ => cut_not_peelable cut (peelable_of_orientation h) pos,
      by simpa only [← h.2.2] using total_indegree h.1⟩
  · rintro ⟨no, total⟩
    obtain ⟨D, h⟩ := exists_of_peelable (peelable_of_no_cut conn zero no) total
    exact ⟨D, h, fun _ k => k.unique h⟩

end SimpleGraph
