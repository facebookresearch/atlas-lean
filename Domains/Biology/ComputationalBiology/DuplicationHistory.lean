/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Backward cherry contractions in the duplication–mutation with complementarity model

The full binary trees `FreeMagma V` carry the original vertex labels at their leaves. A live
vertex carries its entire clade and the particular original label that survived. Joining two
live clades builds their original parent; read backwards from the resulting forest, only sibling
clades can have been joined. The order in which live vertices are stored has no significance.

Source: S. Li, K. P. Choi, T. Wu and L. Zhang, *Reconstruction of network evolutionary history
from extant network topology and duplication history*, arXiv:1203.2430v1, §2 and Appendix.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.DMC

variable {V : Type*}

/-- The original leaves belonging to a clade. -/
def leaves : FreeMagma V → Set V
  | .of x => {x}
  | .mul a b => leaves a ∪ leaves b

/-- At least one observed edge crosses from the first clade to the second. -/
def Cross (G : SimpleGraph V) (a b : FreeMagma V) : Prop :=
  ∃ x ∈ leaves a, ∃ y ∈ leaves b, G.Adj x y

/-- Crossing is symmetric because the observed graph is undirected. -/
theorem cross_comm (G : SimpleGraph V) (a b : FreeMagma V) :
    Cross G a b ↔ Cross G b a := by
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;> exact ⟨y, hy, x, hx, h.symm⟩

/-- A contraction joins the descendant sets; crossing into their union is a disjunction. -/
theorem cross_join (G : SimpleGraph V) (a b c : FreeMagma V) :
    Cross G (a * b) c ↔ Cross G a c ∨ Cross G b c := by
  change (∃ x ∈ leaves a ∪ leaves b, ∃ y ∈ leaves c, G.Adj x y) ↔ _
  grind [Cross]

/-- The graph on a frontier indexed by its live vertices: loops are dropped and multiple
witnessing original edges give only one adjacency. -/
def frontierGraph {I : Type*} (G : SimpleGraph V) (tree : I → FreeMagma V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ Cross G (tree i) (tree j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, (cross_comm G _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The singleton frontier recovers the observed graph, including isolated vertices. -/
theorem frontierGraph_singletons (G : SimpleGraph V) : frontierGraph G FreeMagma.of = G := by
  ext i j
  change (i ≠ j ∧ Cross G (.of i) (.of j)) ↔ _
  simp [Cross, leaves, and_iff_right_of_imp (fun h : G.Adj i j => h.ne)]

/-- One surviving label at a frontier clade. Its membership is preserved by contraction. -/
structure Live (V : Type*) where
  tree : FreeMagma V
  label : V
  member : label ∈ leaves tree

/-- Initially every observed vertex is its own representative. -/
def Live.singleton (x : V) : Live V := ⟨.of x, x, rfl⟩

/-- Join the two child clades, retaining the left or right representative. The two choices
have the same tree but generally give different labelled histories. -/
def Live.join (a b : Live V) (keepLeft : Bool) : Live V where
  tree := a.tree * b.tree
  label := if keepLeft then a.label else b.label
  member := by
    cases keepLeft
    · exact Or.inr b.member
    · exact Or.inl a.member

/-- A sequence of physical contractions from the observed singleton frontier. Permuting the
storage order before choosing a pair is free; no permutation counts as a duplication. -/
inductive Run (vertices : List V) : List (Live V) → Type _ where
  | start : Run vertices (vertices.map Live.singleton)
  | reorder {s t : List (Live V)} (prior : Run vertices s) (perm : s.Perm t) : Run vertices t
  | join {s rest : List (Live V)} (prior : Run vertices s) (a b : Live V)
      (cherry : s.Perm (a :: b :: rest)) (keepLeft : Bool) :
      Run vertices (a.join b keepLeft :: rest)

/-- The collapse of the first two slots onto one; every outsider keeps its own slot. -/
def collapse {I : Type*} : Option (Option I) → Option I := Option.join

/-- Pushing the graph forward identifies the two siblings, drops the sibling edge, takes the
union of their neighborhoods and changes no edge between outsiders. -/
theorem map_cherry {I : Type*} (G : SimpleGraph V) (a b : FreeMagma V) (r : I → FreeMagma V) :
    (frontierGraph G (Option.elim' a (Option.elim' b r))).map collapse =
      frontierGraph G (Option.elim' (a * b) r) := by
  ext i j
  rw [SimpleGraph.map_adj']
  have rightJoin (c : FreeMagma V) : Cross G c (a * b) ↔ Cross G c a ∨ Cross G c b := by
    rw [cross_comm G c (a * b), cross_join, cross_comm G a c, cross_comm G b c]
  cases i <;> cases j <;>
    simp [collapse, Option.join, frontierGraph, Option.elim', Option.exists, cross_join, rightJoin,
      exists_or]

/-- An enumeration without repetitions, identifying the extant labels with all vertices of `G`. -/
structure Observation (V : Type*) where
  vertices : List V
  nodup : vertices.Nodup
  covers : ∀ x, x ∈ vertices

/-- A complete history for these roots: exactly their trees, with one surviving label per root.
The storage permutation on the finish line is not a history step. -/
structure History (obs : Observation V) (forest : List (FreeMagma V)) where
  final : List (Live V)
  run : Run obs.vertices final
  roots : final.map Live.tree = forest

/-- Contraction never introduces a duplicate surviving label. -/
theorem Run.labels_nodup {vs : List V} {s : List (Live V)} (h : Run vs s)
    (hv : vs.Nodup) : (s.map Live.label).Nodup := by
  induction h with
  | start => simpa [List.map_map, Function.comp_def, Live.singleton]
  | reorder _ perm ih => exact (perm.map Live.label).nodup_iff.mp ih
  | join prior a b perm keep ih =>
    have hn := ((perm.map Live.label).nodup_iff).mp ih
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    cases keep <;> simp [Live.join, hn]

namespace History
variable {obs : Observation V} {forest : List (FreeMagma V)}

/-- Bijection from root positions to the actual surviving vertex labels. -/
noncomputable def survivors (h : History obs forest) :
    Fin forest.length ≃ {x // x ∈ h.final.map Live.label} := by
  classical
  have len : forest.length = (h.final.map Live.label).length := by
    simpa using congrArg List.length h.roots.symm
  exact (finCongr len).trans ((h.run.labels_nodup obs.nodup).getEquiv _)

/-- The seed on surviving labels, computed from the last frontier of the backward history. -/
noncomputable def seed (G : SimpleGraph V) (h : History obs forest) :
    SimpleGraph {x // x ∈ h.final.map Live.label} :=
  frontierGraph G (fun x => (h.final.map Live.tree).get
    (Fin.cast (by simpa using congrArg List.length h.roots.symm) (h.survivors.symm x)))

private theorem seed_tree (h : History obs forest) (i : Fin forest.length) :
    (h.final.map Live.tree).get (Fin.cast (congrArg List.length h.roots.symm) i) =
      forest.get i :=
  List.getElem_of_eq h.roots _

/-- Complete histories have isomorphic seeds even when they retain different labels. -/
noncomputable def seedIso (G : SimpleGraph V) (h k : History obs forest) :
    h.seed G ≃g k.seed G where
  toEquiv := h.survivors.symm.trans k.survivors
  map_rel_iff' := by
    intro i j
    change ((_ ≠ _) ∧ Cross G _ _) ↔ ((_ ≠ _) ∧ Cross G _ _)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, seed_tree]
    simp

end History

/-- The original labels of a clade, each leaf occurrence counted once. -/
def leafList : FreeMagma V → List V
  | .of v => [v]
  | .mul a b => leafList a ++ leafList b

/-- All original leaf occurrences are conserved by every backward contraction. In particular,
for an observed enumeration this is a partition, with no repeated or missing vertex. -/
theorem Run.partition {vs : List V} {s : List (Live V)} (h : Run vs s) :
    (s.flatMap (fun a => leafList a.tree)).Perm vs := by
  induction h with
  | start => simp [List.flatMap_map, Live.singleton, leafList]
  | reorder _ p ih => exact (p.flatMap_right _).symm.trans ih
  | join _ a b p k ih =>
    simpa [Live.join, leafList, List.append_assoc] using
      (p.flatMap_right (fun v => leafList v.tree)).symm.trans ih

/-- The sibling clades and all other live clades immediately before a single contraction. -/
structure Cherry (V : Type*) where
  left : FreeMagma V
  right : FreeMagma V
  others : List (FreeMagma V)

/-- Actual contractions in backward order; changes of storage order do not count. -/
def Run.steps {vs : List V} {s : List (Live V)} : Run vs s → List (Cherry V)
  | .start => []
  | .reorder h _ => h.steps
  | .join (rest := r) h a b _ _ => h.steps ++ [⟨a.tree, b.tree, r.map Live.tree⟩]

private theorem mem_leafList (a : FreeMagma V) (x : V) : x ∈ leafList a ↔ x ∈ leaves a := by
  induction a using FreeMagma.recOnMul with
  | ih1 v => simp [leafList, leaves]
  | ih2 a b ha hb => change x ∈ leafList a ++ leafList b ↔ x ∈ leaves a ∪ leaves b; simp [ha, hb]

/-- Every extant vertex belongs to a unique current clade at every stage of the history. -/
theorem Run.unique_slot {obs : Observation V} {s : List (Live V)} (h : Run obs.vertices s) (x : V) :
    ∃! i : Fin s.length, x ∈ leaves (s.get i).tree := by
  have hnd := h.partition.nodup_iff.mpr obs.nodup
  have pw := (List.nodup_flatMap.mp hnd).2
  have hx := h.partition.mem_iff.mpr (obs.covers x)
  obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  refine ⟨i, (mem_leafList _ _).mp hx, ?_⟩
  intro j hj
  have hj' := (mem_leafList _ _).mpr hj
  by_contra hji
  rcases lt_or_gt_of_ne hji with hij | hij
  · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp pw j i j.isLt i.isLt hij) hj' hx
  · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp pw i j i.isLt j.isLt hij) hx hj'

/-- Send an original label to the unique frontier clade containing it. -/
noncomputable def Run.slot {obs : Observation V} {s : List (Live V)} (h : Run obs.vertices s)
    (x : V) : Fin s.length := (h.unique_slot x).exists.choose

/-- The stage graph is exactly the loopless simple image of the observed graph on the frontier. -/
theorem Run.map_slot {obs : Observation V} {s : List (Live V)} (h : Run obs.vertices s)
    (G : SimpleGraph V) :
    G.map (h.slot (obs := obs)) = frontierGraph G (fun i => (s.get i).tree) := by
  have fiber (x : V) (i : Fin s.length) :
      h.slot (obs := obs) x = i ↔ x ∈ leaves (s.get i).tree := by
    have hx := (h.unique_slot (obs := obs) x).exists.choose_spec
    exact ⟨fun e => e ▸ hx, fun hi => (h.unique_slot (obs := obs) x).unique hx hi⟩
  ext i j
  rw [SimpleGraph.map_adj']
  change (_ ∧ _) ↔ (_ ∧ Cross G _ _)
  simp only [fiber, Cross]
  grind

private theorem assemble_tree (vs : List V) (t : FreeMagma V) (r : List (Live V))
    (h : Run vs ((leafList t).map Live.singleton ++ r)) :
    ∃ v : Live V, v.tree = t ∧ Nonempty (Run vs (v :: r)) := by
  induction t using FreeMagma.recOnMul generalizing r with
  | ih1 x => exact ⟨Live.singleton x, rfl, ⟨h⟩⟩
  | ih2 a b ha hb =>
    change Run vs ((leafList a ++ leafList b).map Live.singleton ++ r) at h
    rw [List.map_append, List.append_assoc] at h
    obtain ⟨x, hx, ⟨h₁⟩⟩ := ha _ h
    obtain ⟨y, hy, ⟨h₂⟩⟩ := hb (x :: r) (h₁.reorder List.perm_middle.symm)
    exact ⟨x.join y true, congrArg₂ (· * ·) hx hy, ⟨h₂.join x y (.swap _ _ r) true⟩⟩

/-- Complete histories exist exactly for forests whose leaves are the observed vertices, each
appearing once. For existence, finish both children before joining their parent. -/
theorem history_nonempty_iff (obs : Observation V) (forest : List (FreeMagma V)) :
    Nonempty (History obs forest) ↔ (forest.flatMap leafList).Perm obs.vertices := by
  constructor
  · rintro ⟨h⟩
    simpa only [← h.roots, List.flatMap_map, Function.comp_def] using h.run.partition
  intro hp
  have build (ts : List (FreeMagma V)) (r : List (Live V))
      (h : Run obs.vertices ((ts.flatMap leafList).map Live.singleton ++ r)) :
      ∃ s : List (Live V), s.map Live.tree = ts ∧ Nonempty (Run obs.vertices (s ++ r)) := by
    induction ts generalizing r with
    | nil => exact ⟨[], rfl, ⟨h⟩⟩
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.map_append, List.append_assoc] at h
      obtain ⟨v, hv, ⟨h₁⟩⟩ := assemble_tree _ t _ h
      obtain ⟨s, hs, ⟨h₂⟩⟩ := ih (v :: r) (h₁.reorder List.perm_middle.symm)
      exact ⟨v :: s, by simp [hv, hs], ⟨h₂.reorder List.perm_middle⟩⟩
  have initial := (Run.start (vertices := obs.vertices)).reorder (hp.symm.map Live.singleton)
  obtain ⟨s, hs, ⟨run⟩⟩ := build forest [] (by simpa using initial)
  exact ⟨⟨s, by simpa using run, hs⟩⟩

end Domains.Biology.ComputationalBiology.DMC
