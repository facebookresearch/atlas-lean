/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Assembly.Omnitig
public import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.Fintype.EquivFin

/-!
# Node-safe junctions in circular reconstructions

In a finite strongly connected directed graph with no parallel edges, consider a non-loop edge.
Can a finite family of positive circular walks visit every vertex without using that edge?
The obstruction is a vertex left on no positive simple cycle by deleting the
edge. Equivalently, after deletion some vertex forms a singleton strongly connected component
and has no self-loop.
Edge lists use the incidence and path conventions of `Omnitig`, but an individual member of a
reconstruction need not cover all edges, or even all vertices.

This is the single **non-loop** edge case of N. Obscura Acosta, V. Mäkinen and A. I. Tomescu,
*A safe and complete algorithm for metagenomic assembly* (2018), Definitions 1–3 and 5 and
Theorem 2, https://doi.org/10.1186/s13015-018-0122-7. Reconstruction circles are required to
have positive length. The two positions of the candidate must fit in one turn of a circle.
There is no assertion about target loops, longer candidates, intersections of certificates,
enumeration, or running time.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.NodeSafeJunction

open Omnitig

variable {V : Type*}

/-- Incidence of ordered vertex pairs; a relation on the vertices selects the actual edges.
There is at most one edge per ordered pair, and a loop is allowed. -/
def incidence (V : Type*) : Multigraph V (V × V) := ⟨Prod.fst, Prod.snd⟩

/-- In a directed graph with edge relation `G`, the listed ordered pairs form a walk from `x`
to `y`: all pairs must be edges, adjacent endpoints agree, and an empty list stays at `x`. -/
def WalkIn (G : V → V → Prop) (x : V) : List (V × V) → V → Prop
  | [], y => x = y
  | e :: p, y => e.1 = x ∧ G e.1 e.2 ∧ WalkIn G e.2 p y

/-- Keep exactly the edges of `G` different from `e`, on the original vertex type. Removing
a pair not in `G` therefore leaves the edge relation unchanged. -/
def deleteEdge (G : V → V → Prop) (e : V × V) (x y : V) : Prop := G x y ∧ (x, y) ≠ e

/-- A nonempty closed edge walk in the directed graph `G`, with arbitrary start position. -/
def IsCircle (G : V → V → Prop) (p : List (V × V)) : Prop := p ≠ [] ∧ ∃ x, WalkIn G x p x

/-- A positive simple cycle based at `x` in `G`: the edge list returns to `x` and is a path
in the incidence graph, which permits only the closing vertex repetition. -/
def CycleAt (G : V → V → Prop) (x : V) (p : List (V × V)) : Prop :=
  WalkIn G x p x ∧ IsPath (incidence V) p

/-- On any raw edge list, a singleton circular match requires at least two positions; incidence
is not checked. On a closed walk with two or more positions, the closing edge counts. -/
def Occurs (e : V × V) (p : List (V × V)) : Prop :=
  2 ≤ p.length ∧ IsCircularSubwalk [e] p

/-- A finite reconstruction in `G` is a family of positive closed walks whose source positions
together contain every vertex. Order and multiplicity of the family do not affect coverage. -/
def Reconstruction (G : V → V → Prop) (R : List (List (V × V))) : Prop :=
  (∀ p ∈ R, IsCircle G p) ∧ ∀ x, ∃ p ∈ R, x ∈ p.map Prod.fst

/-- The candidate is an edge of `G`, a finite positive circular reconstruction exists, and
every such family has a member containing the edge in two consecutive circular positions. -/
def NodeSafe (G : V → V → Prop) (e : V × V) : Prop :=
  G e.1 e.2 ∧ (∃ R, Reconstruction G R) ∧ ∀ R, Reconstruction G R → ∃ p ∈ R, Occurs e p

/-- A vertex certifies a candidate ordered pair if it occurs in every positive simple cycle
of `G` based there. This universal condition alone need not imply a cycle exists. -/
def Certifies (G : V → V → Prop) (e : V × V) (x : V) : Prop :=
  ∀ p, CycleAt G x p → Occurs e p

variable {G : V → V → Prop} {x y z : V} {p q : List (V × V)} {e : V × V}

private theorem join (hp : WalkIn G x p y) (hq : WalkIn G y q z) : WalkIn G x (p ++ q) z := by
  induction p generalizing x with
  | nil => exact (hp : x = y) ▸ hq
  | cons a p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

private theorem splitWalk (h : WalkIn G x (p ++ q) y) :
    ∃ z, WalkIn G x p z ∧ WalkIn G z q y := by
  induction p generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons a p ih =>
    obtain ⟨z, h₁, h₂⟩ := ih h.2.2
    exact ⟨z, ⟨h.1, h.2.1, h₁⟩, h₂⟩

private theorem incident (h : WalkIn G x p y) : IsWalk (incidence V) p := by
  induction p generalizing x with
  | nil => exact .nil
  | cons a p ih =>
    cases p with
    | nil => exact .singleton _
    | cons b p => exact .cons_cons h.2.2.1.symm (ih h.2.2)

private theorem start_mem (h : WalkIn G x p y) (hn : p ≠ []) : x ∈ p.map Prod.fst := by
  cases p with
  | nil => contradiction
  | cons a p => simp [← h.1]

private theorem erase_iff : WalkIn (deleteEdge G e) x p y ↔ WalkIn G x p y ∧ e ∉ p := by
  induction p generalizing x with
  | nil => simp [WalkIn]
  | cons a p ih =>
    simp only [WalkIn, deleteEdge, Prod.mk.eta, ih, List.mem_cons, not_or]
    tauto

private theorem singleton_match : IsCircularSubwalk [e] p ↔ e ∈ p := by
  constructor
  · rintro ⟨k, hk⟩
    exact List.mem_of_getElem? (by simpa using hk 0 (by simp))
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    refine ⟨i, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by simpa using hj
    simp [Nat.mod_eq_of_lt hi, hi, he]

/-- On a positive circular walk in `G`, a non-loop edge has a two-position circular occurrence
exactly when it is among the edges of the walk. This includes the edge closing the circle. -/
theorem occurs_iff_mem (hc : IsCircle G p) (hne : e.1 ≠ e.2) : Occurs e p ↔ e ∈ p := by
  refine ⟨fun h => singleton_match.mp h.2, fun hm => ⟨?_, singleton_match.mpr hm⟩⟩
  obtain ⟨_, x, hx⟩ := hc
  cases p with
  | nil => simp at hm
  | cons a p =>
    cases p with
    | nil =>
      obtain rfl : e = a := by simpa using hm
      exact (hne (hx.1.trans (hx.2.2 : e.2 = x).symm)).elim
    | cons b p => simp

private theorem toChain (h : WalkIn G x p y) : (x :: p.map Prod.snd).IsChainFromTo G x y := by
  induction p generalizing x with
  | nil => exact (h : x = y) ▸ List.isChainFromTo_singleton
  | cons a p ih => exact (ih h.2.2).cons (h.1 ▸ h.2.1)

private theorem fromChain {s : List V} (h : s.IsChainFromTo G x y) :
    ∃ p, WalkIn G x p y ∧ x :: p.map Prod.snd = s := by
  induction h using List.IsChainFromTo.head_induction_on with
  | h_refl => exact ⟨[], rfl, rfl⟩
  | @h_head a b c s hab _ ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    exact ⟨(a, b) :: p, ⟨rfl, hab, hp⟩, rfl⟩

private theorem walk_iff_reflTransGen : (∃ p, WalkIn G x p y) ↔ Relation.ReflTransGen G x y := by
  constructor
  · rintro ⟨p, hp⟩
    exact (toChain hp).reflTransGen
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p ++ [(b, c)], join hp ⟨rfl, hbc, rfl⟩⟩

private theorem simpleRoute (h : WalkIn G x p y) :
    ∃ q, WalkIn G x q y ∧ (x :: q.map Prod.snd).Nodup := by
  obtain ⟨s, hchain, hs⟩ := (toChain h).exists_nodup
  obtain ⟨q, hq, rfl⟩ := fromChain hchain
  exact ⟨q, hq, hs⟩

private theorem cycle_of_return (h : WalkIn G x p x) (hn : p ≠ []) : ∃ c, CycleAt G x c := by
  induction p using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l a _ =>
    obtain ⟨z, hl, ha⟩ := splitWalk (p := l) (q := [a]) h
    obtain ⟨q, hq, hs⟩ := simpleRoute hl
    have hend : a.2 = x := ha.2.2
    have hw := join hq ha
    refine ⟨q ++ [a], hw, by simp, incident hw, ?_, ?_⟩
    · change ((q ++ [a]).map Prod.snd).Nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨(List.nodup_cons.mp hs).2, by simp, ?_⟩
      intro v hv w hw' he
      have hwa : w = x := by simpa [hend] using hw'
      exact (List.nodup_cons.mp hs).1 ((he.trans hwa) ▸ hv)
    · intro b hb
      have hbstart : b.1 = x := by
        obtain ⟨r, heq⟩ := List.head?_eq_some_iff.mp hb
        rw [heq] at hw
        exact hw.1
      simpa [incidence, hbstart, List.map_append] using (List.nodup_cons.mp hs).1

private theorem reroot (hc : IsCircle G p) (hx : x ∈ p.map Prod.fst) :
    ∃ q, q ≠ [] ∧ WalkIn G x q x := by
  obtain ⟨_, z, hz⟩ := hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
  obtain ⟨u, hl, hr⟩ := splitWalk (p := l) (q := b :: r) hz
  exact ⟨(b :: r) ++ l, by simp, hr.1.symm ▸ join hr hl⟩

private theorem restrict_iff (good : V × V → Prop) :
    WalkIn (fun a b => G a b ∧ good (a, b)) x p y ↔ WalkIn G x p y ∧ ∀ a ∈ p, good a := by
  induction p generalizing x with
  | nil => simp [WalkIn]
  | cons a p ih => simp only [WalkIn, ih, Prod.mk.eta, List.forall_mem_cons]; tauto

/-- If a positive closed walk in `G` visits `x`, its used edges support a positive simple cycle
based at `x`. The cycle need not occupy a contiguous interval of the closed walk. -/
theorem exists_cycle_in_support (hc : IsCircle G p) (hx : x ∈ p.map Prod.fst) :
    ∃ c, CycleAt G x c ∧ ∀ a ∈ c, a ∈ p := by
  let H := fun a b => G a b ∧ (a, b) ∈ p
  obtain ⟨hn, z, hz⟩ := hc
  have hc' : IsCircle H p := ⟨hn, z, (restrict_iff (· ∈ p)).mpr ⟨hz, fun _ => id⟩⟩
  obtain ⟨q, hq, hw⟩ := reroot hc' hx
  obtain ⟨c, h, hs⟩ := cycle_of_return hw hq
  obtain ⟨h₁, h₂⟩ := (restrict_iff (· ∈ p)).mp h
  exact ⟨c, ⟨h₁, hs⟩, h₂⟩

/-- For a non-loop candidate, a vertex certifies that edge in `G` exactly when no positive
simple cycle through that vertex survives deletion of the candidate. -/
theorem certifies_iff_no_cycle (hne : e.1 ≠ e.2) :
    Certifies G e x ↔ ¬ ∃ c, CycleAt (deleteEdge G e) x c := by
  constructor
  · rintro h ⟨c, hw, hs⟩
    obtain ⟨hw', hm⟩ := erase_iff.mp hw
    exact hm ((occurs_iff_mem ⟨hs.1, x, hw'⟩ hne).mp (h c ⟨hw', hs⟩))
  · intro h c hc
    apply (occurs_iff_mem ⟨hc.2.1, x, hc.1⟩ hne).mpr
    by_contra hm
    exact h ⟨c, erase_iff.mpr ⟨hc.1, hm⟩, hc.2⟩

private theorem family_of_cycles [Finite V] (h : ∀ x, ∃ c, CycleAt G x c) :
    ∃ R, Reconstruction G R := by
  classical
  let _ := Fintype.ofFinite V
  choose c hc using h
  let R := Finset.univ.toList.map c
  refine ⟨R, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hc x).2.1, x, (hc x).1⟩
  · intro x
    exact ⟨c x, List.mem_map.mpr ⟨x, by simp, rfl⟩, start_mem (hc x).1 (hc x).2.1⟩

/-- In a finite strongly connected directed graph with at least two vertices, a finite
node-covering family of positive circular walks exists. -/
theorem exists_reconstruction [Finite V] [Nontrivial V] (hG : ∀ x y, Relation.ReflTransGen G x y) :
    ∃ R, Reconstruction G R := by
  apply family_of_cycles
  intro x
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p, hp⟩ := walk_iff_reflTransGen.mpr (hG x y)
  obtain ⟨q, hq⟩ := walk_iff_reflTransGen.mpr (hG y x)
  have hn : p ≠ [] := by rintro rfl; exact hy (hp : x = y).symm
  exact cycle_of_return (join hp hq) (by simp [hn])

/-- For a finite directed graph `G` and a non-loop candidate, an actual positive circular
node cover avoiding the candidate exists exactly when every vertex has a positive simple cycle
in the graph with that edge deleted. -/
theorem avoiding_reconstruction_iff [Finite V] (hne : e.1 ≠ e.2) :
    (∃ R, Reconstruction G R ∧ ∀ p ∈ R, ¬ Occurs e p) ↔
      ∀ x, ∃ c, CycleAt (deleteEdge G e) x c := by
  constructor
  · rintro ⟨R, hR, ha⟩ x
    obtain ⟨p, hp, hx⟩ := hR.2 x
    obtain ⟨c, hc, hsub⟩ := exists_cycle_in_support (hR.1 p hp) hx
    refine ⟨c, erase_iff.mpr ⟨hc.1, ?_⟩, hc.2⟩
    exact fun he => ha p hp ((occurs_iff_mem (hR.1 p hp) hne).mpr (hsub _ he))
  · intro h
    obtain ⟨R, hR⟩ := family_of_cycles h
    have hc (p) (hp : p ∈ R) : IsCircle G p ∧ e ∉ p := by
      obtain ⟨hn, x, hw⟩ := hR.1 p hp
      obtain ⟨hg, ha⟩ := erase_iff.mp hw
      exact ⟨⟨hn, x, hg⟩, ha⟩
    exact ⟨R, ⟨fun p hp => (hc p hp).1, hR.2⟩,
      fun p hp ho => (hc p hp).2 ((occurs_iff_mem (hc p hp).1 hne).mp ho)⟩

/-- In a finite strongly connected directed graph, a given non-loop
edge is node-safe for positive circular reconstruction families if and only if deleting it
leaves a vertex on no positive simple cycle. Loops at other vertices are allowed. -/
theorem nodeSafe_iff_exists_vertex_without_cycle_after_delete [Finite V]
    (hG : ∀ x y, Relation.ReflTransGen G x y)
    (he : G e.1 e.2) (hne : e.1 ≠ e.2) :
    NodeSafe G e ↔ ∃ x, ¬ ∃ c, CycleAt (deleteEdge G e) x c := by
  classical
  have := nontrivial_of_ne e.1 e.2 hne
  constructor
  · intro hs
    by_contra! h
    obtain ⟨R, hr, ha⟩ := (avoiding_reconstruction_iff hne).mpr h
    obtain ⟨p, hp, ho⟩ := hs.2.2 R hr
    exact ha p hp ho
  · rintro ⟨x, hx⟩
    refine ⟨he, exists_reconstruction hG, ?_⟩
    intro R hr
    by_contra! ha
    exact hx ((avoiding_reconstruction_iff hne).mp ⟨R, hr, ha⟩ x)

private theorem cycle_iff_companion : (∃ c, CycleAt G x c) ↔
    G x x ∨ ∃ y, y ≠ x ∧ Relation.ReflTransGen G x y ∧ Relation.ReflTransGen G y x := by
  constructor
  · rintro ⟨p, hw, hs⟩
    cases p with
    | nil => exact (hs.1 rfl).elim
    | cons a p =>
      by_cases ha : a.2 = x
      · exact Or.inl (by simpa only [hw.1, ha] using hw.2.1)
      · exact Or.inr ⟨a.2, ha, .single (hw.1 ▸ hw.2.1),
          walk_iff_reflTransGen.mp ⟨p, hw.2.2⟩⟩
  · rintro (h | ⟨y, hy, hf, hb⟩)
    · exact cycle_of_return (p := [(x, x)]) ⟨rfl, h, rfl⟩ (by simp)
    · obtain ⟨p, hp⟩ := walk_iff_reflTransGen.mpr hf
      obtain ⟨q, hq⟩ := walk_iff_reflTransGen.mpr hb
      have hn : p ≠ [] := by rintro rfl; exact hy (hp : x = y).symm
      exact cycle_of_return (join hp hq) (by simp [hn])

/-- A non-loop edge of a finite strongly connected directed graph is node-safe precisely when,
after deletion, some vertex has no loop and the
only vertex mutually reachable with it is itself (a singleton strongly connected component). -/
theorem nodeSafe_iff_exists_loopless_singleton_component_after_delete [Finite V]
    (hG : ∀ x y, Relation.ReflTransGen G x y)
    (he : G e.1 e.2) (hne : e.1 ≠ e.2) :
    NodeSafe G e ↔ ∃ x, ¬ deleteEdge G e x x ∧
      ∀ y, Relation.ReflTransGen (deleteEdge G e) x y →
        Relation.ReflTransGen (deleteEdge G e) y x → y = x := by
  rw [nodeSafe_iff_exists_vertex_without_cycle_after_delete hG he hne]
  apply exists_congr
  intro x
  rw [cycle_iff_companion]
  classical
  constructor
  · intro h
    exact ⟨fun hl => h (.inl hl), fun y hf hb => by
      by_contra hy
      exact h (.inr ⟨y, hy, hf, hb⟩)⟩
  · rintro ⟨hl, hc⟩ (h | ⟨y, hy, hf, hb⟩)
    · exact hl h
    · exact hy (hc y hf hb)

private theorem end_mem (h : WalkIn G x p y) (hn : p ≠ []) : y ∈ p.map Prod.snd := by
  induction p generalizing x with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => exact List.mem_cons.mpr (Or.inl (h.2.2 : a.2 = y).symm)
    | cons b p => exact List.mem_cons_of_mem _ (ih h.2.2 (by simp))

private theorem path_eq_singleton (hw : WalkIn G e.1 p e.2) (hs : IsPath (incidence V) p)
    (hm : e ∈ p) : p = [e] := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨z, hl, hr⟩ := splitWalk (p := l) (q := e :: r) hw
  have hlz : l = [] := by
    by_contra hn
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hn
    have hstart := hs.2.2.2 a (by simp)
    have hend := end_mem hl (by simp)
    apply hstart
    change a.1 ∈ (((a :: s) ++ e :: r).map Prod.snd).dropLast
    rw [List.map_append, List.map_cons (a := e), List.dropLast_append_cons]
    exact List.mem_append_left _ ((hl.1.trans hr.1).symm ▸ hend)
  subst l
  have hrz : r = [] := by
    by_contra hn
    exact (List.nodup_cons.mp hs.2.2.1).1 (end_mem hr.2.2 hn)
  simp [hrz]

private theorem bypass (hp : Relation.ReflTransGen G x y)
    (h : Relation.ReflTransGen (deleteEdge G e) e.1 e.2) :
    Relation.ReflTransGen (deleteEdge G e) x y := by
  induction hp with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    apply ih.trans
    by_cases he : (a, b) = e
    · simpa only [← he] using h
    · exact .single ⟨hab, he⟩

/-- In a finite strongly connected directed graph, if a non-loop edge
is node-safe for finite positive circular reconstructions, the only simple path between its
ordered endpoints is the singleton edge list. -/
theorem path_unique_of_nodeSafe [Finite V] (hG : ∀ x y, Relation.ReflTransGen G x y)
    (hne : e.1 ≠ e.2) (hs : NodeSafe G e) (hw : WalkIn G e.1 p e.2)
    (hp : IsPath (incidence V) p) : p = [e] := by
  by_contra hdiff
  have ha : e ∉ p := fun hm => hdiff (path_eq_singleton hw hp hm)
  have hdetour := walk_iff_reflTransGen.mp ⟨p, erase_iff.mpr ⟨hw, ha⟩⟩
  obtain ⟨x, _, hsingle⟩ :=
    (nodeSafe_iff_exists_loopless_singleton_component_after_delete hG hs.1 hne).mp hs
  have := nontrivial_of_ne e.1 e.2 hne
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (hsingle y (bypass (hG x y) hdetour) (bypass (hG y x) hdetour))

/-- In a finite strongly connected directed graph, a non-loop edge is
node-safe for finite positive circular reconstructions iff its singleton is the unique simple
path between its endpoints and some vertex certifies it on every positive simple cycle there.
This is Theorem 2 of Obscura Acosta, Mäkinen and Tomescu (2018) for a single non-loop edge. -/
theorem nodeSafe_iff_unique_path_and_certificate [Finite V]
    (hG : ∀ x y, Relation.ReflTransGen G x y) (he : G e.1 e.2) (hne : e.1 ≠ e.2) :
    NodeSafe G e ↔ (∀ p, WalkIn G e.1 p e.2 → IsPath (incidence V) p → p = [e]) ∧
      ∃ x, Certifies G e x := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := (nodeSafe_iff_exists_vertex_without_cycle_after_delete hG he hne).mp hs
    exact ⟨fun _ => path_unique_of_nodeSafe hG hne hs, x, (certifies_iff_no_cycle hne).mpr hx⟩
  · rintro ⟨_, x, hx⟩
    exact (nodeSafe_iff_exists_vertex_without_cycle_after_delete hG he hne).mpr
      ⟨x, (certifies_iff_no_cycle hne).mp hx⟩

end Cslib.Bioinformatics.Assembly.NodeSafeJunction
