/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.FibonacciHeap.Marked
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log

/-!
# Rank and amortized work of marked Fibonacci heaps

The proof follows the pointer transitions. In particular, the temporary forest during
consolidation has its parentless handles partitioned between pending inputs and occupied bins.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkedFibonacci

universe u

open scoped List
open Heap

variable {α : Type u}

private def Edge (h : Heap α) (y x : Nat) : Prop :=
  x ∈ h.live ∧ y ∈ h.children x

/-- Ownership, parent agreement, and absence of cycles for the live child pointers. -/
private structure Forest (h : Heap α) : Prop where
  nodup : ∀ x ∈ h.live, (h.children x).Nodup
  edge : ∀ {y x}, Edge h y x ↔ y ∈ h.live ∧ h.parent y = some x
  acc : ∀ x, Acc (Edge h) x

private theorem Forest.child_live {h : Heap α} (f : Forest h) {y x : Nat}
    (hx : x ∈ h.live) (hy : y ∈ h.children x) : y ∈ h.live :=
  (f.edge.mp ⟨hx, hy⟩).1

private theorem edge_mono_acc {h g : Heap α} (f : Forest h)
    (sub : ∀ {a b}, Edge g a b → Edge h a b) (x : Nat) : Acc (Edge g) x := by
  induction f.acc x with
  | intro y _ ih => exact ⟨y, fun z hz => ih z (sub hz)⟩

private theorem Forest.not_self {h : Heap α} (f : Forest h) (x : Nat) : ¬ Edge h x x := by
  induction f.acc x with
  | intro y _ ih => exact fun hy => ih y hy hy

private theorem Forest.empty (dummy : α) : Forest (Heap.empty dummy) where
  nodup := by simp [Heap.empty]
  edge := by simp [Edge, Heap.empty]
  acc := fun x => ⟨x, by simp [Edge, Heap.empty]⟩

private theorem Forest.insert [LinearOrder α] {h : Heap α} (f : Forest h)
    {x : Nat} (k : α) (fresh : x ∉ h.live) : Forest (h.insert x k) := by
  have noChild : ∀ p ∈ h.live, x ∉ h.children p :=
    fun p hp hx => fresh (f.child_live hp hx)
  have edgeEq : ∀ {y p}, Edge (h.insert x k) y p ↔ Edge h y p := by
    intro y p
    by_cases hp : p = x
    · subst p
      simp [Edge, Heap.insert, fresh]
    · simp [Edge, Heap.insert, hp]
  refine ⟨?_, ?_, edge_mono_acc f (fun ez => edgeEq.mp ez)⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp [Heap.insert]
    · simpa [Heap.insert, Function.update_apply, ne_of_mem_of_not_mem hp fresh] using f.nodup p hp
  · intro y p
    rw [edgeEq, f.edge]
    by_cases hy : y = x
    · subst y
      simp [Heap.insert, fresh]
    · simp [Heap.insert, hy]

private theorem Forest.cut {h : Heap α} (f : Forest h) {x p : Nat}
    (hx : x ∈ h.live) (xp : h.parent x = some p) : Forest (h.cut x p) := by
  have er : Edge h x p := f.edge.mpr ⟨hx, xp⟩
  have ee : ∀ {y q}, Edge (h.cut x p) y q ↔ Edge h y q ∧ y ≠ x := by
    intro y q
    by_cases hq : q = p
    · subst q
      simp only [Edge, Heap.cut, Function.update_self]
      rw [List.Nodup.mem_erase_iff (f.nodup p er.1)]
      tauto
    · have nxy : ¬ Edge h x q := fun he =>
        hq (Option.some.inj ((f.edge.mp he).2.symm.trans xp))
      simp only [Edge, Heap.cut, Function.update_of_ne hq]
      constructor
      · intro he
        exact ⟨he, fun e => nxy (e ▸ he)⟩
      · exact And.left
  refine ⟨?_, ?_, edge_mono_acc f (fun ez => (ee.mp ez).1)⟩
  · intro q hq
    by_cases eq : q = p
    · subst q
      simpa only [Heap.cut, Function.update_self] using (f.nodup p hq).sublist List.erase_sublist
    · simpa [Heap.cut, Function.update_apply, eq] using f.nodup q hq
  · intro y q
    rw [ee, f.edge]
    by_cases hy : y = x
    · simp [Heap.cut, hy]
    · simp [Heap.cut, hy]

private theorem Forest.attach {h : Heap α} (f : Forest h) {x y : Nat}
    (hx : x ∈ h.live) (hy : y ∈ h.live) (hxy : x ≠ y)
    (px : h.parent x = none) (py : h.parent y = none) : Forest (h.attach x y) := by
  have ex : ∀ {p}, ¬ Edge h x p := fun e => by simpa [px] using (f.edge.mp e).2
  have ey : ∀ {p}, ¬ Edge h y p := fun e => by simpa [py] using (f.edge.mp e).2
  have ee : ∀ {a b}, Edge (h.attach x y) a b ↔ Edge h a b ∨ (a = y ∧ b = x) := by
    intro a b
    by_cases hb : b = x
    · subst b
      simp [Edge, Heap.attach, hx, eq_comm, or_comm]
    · simp [Edge, Heap.attach, hb]
  have away (z : Nat) (hz : z ≠ x) : Acc (Edge (h.attach x y)) z := by
    induction f.acc z with
    | intro q _ ih =>
      refine ⟨q, fun w hw => ?_⟩
      rcases ee.mp hw with hw | ⟨_, eq⟩
      · exact ih w hw (fun eq => ex (eq ▸ hw))
      · exact (hz eq).elim
  refine ⟨?_, ?_, fun z => ?_⟩
  · intro z hz
    by_cases eq : z = x
    · subst z
      simp only [Heap.attach, Function.update_self, List.nodup_append, f.nodup x hz,
        List.nodup_singleton, true_and]
      intro a ha b hb eq
      have byEq := List.mem_singleton.mp hb
      subst b a
      exact ey ⟨hx, ha⟩
    · simpa [Heap.attach, Function.update_apply, eq] using f.nodup z hz
  · intro a b
    rw [ee, f.edge]
    by_cases ha : a = y
    · subst a
      simp [Heap.attach, py, hy, eq_comm]
    · simp [Heap.attach, ha]
  · refine ⟨z, fun w hw => ?_⟩
    rcases ee.mp hw with hw | ⟨eq, _⟩
    · exact away w (fun e => ex (e ▸ hw))
    · exact eq ▸ away y hxy.symm

private theorem Forest.meld [LinearOrder α] {h g : Heap α} (f : Forest h) (fg : Forest g)
    (sep : Disjoint h.live g.live) : Forest (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  have ee : ∀ {a b}, Edge (h.meld g) a b ↔ Edge h a b ∨ Edge g a b := by
    intro a b
    by_cases hb : b ∈ h.live
    · simp [Edge, Heap.meld, hb, show b ∉ g.live from fun hg => disj hb hg]
    · simp [Edge, Heap.meld, hb]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hh : x ∈ h.live
    · simpa [Heap.meld, hh] using f.nodup x hh
    · simpa [Heap.meld, hh] using fg.nodup x (by simpa [Heap.meld, hh] using hx)
  · intro a b
    rw [ee, f.edge, fg.edge]
    by_cases ha : a ∈ h.live
    · simp [Heap.meld, ha, show a ∉ g.live from fun hg => disj ha hg]
    · simp [Heap.meld, ha]
  · have accLeft (x : Nat) (hx : x ∈ h.live) : Acc (Edge (h.meld g)) x := by
      induction f.acc x with
      | intro y _ ih =>
        refine ⟨y, fun z hz => ?_⟩
        rcases ee.mp hz with hz | hz
        · exact ih z hz (f.edge.mp hz).1
        · exact (disj hx hz.1).elim
    have accRight (x : Nat) (hx : x ∈ g.live) : Acc (Edge (h.meld g)) x := by
      induction fg.acc x with
      | intro y _ ih =>
        refine ⟨y, fun z hz => ?_⟩
        rcases ee.mp hz with hz | hz
        · exact (disj hz.1 hx).elim
        · exact ih z hz (fg.edge.mp hz).1
    intro x
    refine ⟨x, fun y hy => ?_⟩
    rcases ee.mp hy with hy | hy
    · exact accLeft y (f.edge.mp hy).1
    · exact accRight y (fg.edge.mp hy).1

-- Passing to a sublist can only move an entry to an earlier position.
private theorem index_sublist {l r : List Nat} (sub : l <+ r) (i : Nat) (hi : i < l.length) :
    ∃ j, ∃ hj : j < r.length, i ≤ j ∧ l[i] = r[j] := by
  induction sub generalizing i with
  | slnil => simp at hi
  | cons a _ ih =>
    obtain ⟨j, hj, hle, heq⟩ := ih i hi
    exact ⟨j + 1, by simpa using hj, by omega, heq⟩
  | cons_cons a _ ih =>
    cases i with
    | zero => exact ⟨0, by simp, Nat.le_refl _, rfl⟩
    | succ i =>
      obtain ⟨j, hj, hle, heq⟩ := ih i (by simpa using hi)
      exact ⟨j + 1, by simpa using hj, by omega, heq⟩

-- The unspent one-child-loss allowance is recorded in the unmarked case. During a cascade
-- only the current loss recipient may temporarily lack the inequality on its incoming edge.
private def loss (h : Heap α) (y : Nat) : Nat := if y ∈ h.marked then 1 else 0

private def Ordered (h : Heap α) (except : Option Nat := none) : Prop :=
  ∀ x ∈ h.live, ∀ (i : Nat) (hi : i < (h.children x).length),
    let y := (h.children x)[i]
    some y ≠ except → i ≤ h.rank y + loss h y

private theorem Ordered.insert [LinearOrder α] {h : Heap α} {x : Nat} (k : α)
    (o : Ordered h) (f : Forest h) (fresh : x ∉ h.live) : Ordered (h.insert x k) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp [Heap.insert]
  · have ch : (h.insert x k).children p = h.children p := by
      simp [Heap.insert, ne_of_mem_of_not_mem hp fresh]
    rw [ch]
    intro i hi
    dsimp only
    intro _
    have ny := ne_of_mem_of_not_mem (f.child_live hp (List.getElem_mem hi)) fresh
    have r : (h.insert x k).rank (h.children p)[i] = h.rank (h.children p)[i] := by
      simp [rank, Heap.insert, ny]
    rw [r]
    exact o p hp i hi (by simp)

private theorem Ordered.meld [LinearOrder α] {h g : Heap α} (o : Ordered h) (og : Ordered g)
    (f : Forest h) (fg : Forest g) (marks : h.marked ⊆ h.live) (marksg : g.marked ⊆ g.live)
    (sep : Disjoint h.live g.live) : Ordered (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  intro p hp
  by_cases hh : p ∈ h.live
  · have ch : (h.meld g).children p = h.children p := by simp [Heap.meld, hh]
    rw [ch]
    intro i hi
    dsimp only
    have hy := f.child_live hh (List.getElem_mem hi)
    have hm : (h.children p)[i] ∉ g.marked := fun hm => disj hy (marksg hm)
    simpa [rank, loss, Heap.meld, hy, hm] using o p hh i hi
  · have ch : (h.meld g).children p = g.children p := by simp [Heap.meld, hh]
    rw [ch]
    intro i hi
    dsimp only
    have pg : p ∈ g.live := (Finset.mem_union.mp hp).resolve_left hh
    have hy := fg.child_live pg (List.getElem_mem hi)
    have hn : (g.children p)[i] ∉ h.live := fun hn => disj hn hy
    have hm : (g.children p)[i] ∉ h.marked := fun hm => hn (marks hm)
    simpa [rank, loss, Heap.meld, hn, hm] using og p pg i hi

private theorem Ordered.attach {h : Heap α} (o : Ordered h) (f : Forest h) {x y : Nat}
    (hx : x ∈ h.live) (hxy : x ≠ y) (px : h.parent x = none) (py : h.parent y = none)
    (eq : h.rank x = h.rank y) : Ordered (h.attach x y) := by
  have nochild {z p : Nat} (hp : p ∈ h.live) (pz : h.parent z = none) : z ∉ h.children p :=
    fun hz => by simpa [pz] using (f.edge.mp ⟨hp, hz⟩).2
  have preserve (p : Nat) (hp : p ∈ h.live) (i : Nat) (hi : i < (h.children p).length) :
      i ≤ (h.attach x y).rank (h.children p)[i] + loss (h.attach x y) (h.children p)[i] := by
    have nx : (h.children p)[i] ≠ x := fun e => nochild hp px (e ▸ List.getElem_mem hi)
    have ny : (h.children p)[i] ≠ y := fun e => nochild hp py (e ▸ List.getElem_mem hi)
    simpa [rank, loss, Heap.attach, nx, ny] using o p hp i hi (by simp)
  intro p hp
  by_cases he : p = x
  · subst p
    simp only [Heap.attach, Function.update_self] at *
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases lt : i < (h.children x).length
    · intro _
      rw [List.getElem_append_left lt]
      exact preserve x hx i lt
    · have hix : i = (h.children x).length := by omega
      subst i
      have le : (h.children x).length ≤ (h.children y).length := eq.le
      simpa [List.getElem_append_right, rank, loss, hxy.symm] using le
  · simp only [Heap.attach, Function.update_of_ne he] at *
    exact fun i hi _ => preserve p hp i hi

private def Owes (h : Heap α) (x : Nat) : Prop :=
  ∀ p ∈ h.live, ∀ (i : Nat) (hi : i < (h.children p).length),
    (h.children p)[i] = x → i ≤ h.rank x + loss h x + 1

private theorem Ordered.cut {h : Heap α} (f : Forest h) {x p : Nat} {exc : Option Nat}
    (o : Ordered h exc) (hx : x ∈ h.live) (xp : h.parent x = some p)
    (he : exc = none ∨ exc = some x) : Ordered (h.cut x p) (some p) ∧ Owes (h.cut x p) p := by
  have ep := f.edge.mpr ⟨hx, xp⟩
  have ch (q : Nat) : (h.cut x p).children q <+ h.children q := by
    by_cases e : q = p
    · subst q
      simpa only [Heap.cut, Function.update_self] using
        (List.erase_sublist (l := h.children p) (a := x))
    · simp [Heap.cut, e]
  have bound (q : Nat) (hq : q ∈ (h.cut x p).live) (i : Nat)
      (hi : i < ((h.cut x p).children q).length) :
      let y := ((h.cut x p).children q)[i]
      i ≤ h.rank y + loss (h.cut x p) y := by
    dsimp only
    obtain ⟨j, hj, hjge, same⟩ := index_sublist (ch q) i hi
    rw [same]
    have ny : (h.children q)[j] ≠ x := by
      intro eq
      have hm := List.getElem_mem hi
      rw [same, eq] at hm
      have qe : q = p := Option.some.inj ((f.edge.mp ⟨hq, List.getElem_mem hj⟩).2.symm.trans
        (eq ▸ xp))
      subst q
      simp only [Heap.cut, Function.update_self] at hm
      exact ((List.Nodup.mem_erase_iff (f.nodup p hq)).mp hm).1 rfl
    have old := o q hq j hj (by rcases he with rfl | rfl <;> simp [ny])
    have : j ≤ h.rank (h.children q)[j] + loss (h.cut x p) (h.children q)[j] := by
      simpa [loss, Heap.cut, ny] using old
    omega
  refine ⟨?_, ?_⟩
  · intro q hq i hi
    dsimp only
    intro hne
    have neq : ((h.cut x p).children q)[i] ≠ p := fun e => hne (congrArg some e)
    have r : (h.cut x p).rank ((h.cut x p).children q)[i] =
        h.rank ((h.cut x p).children q)[i] := by
      exact congrArg List.length (Function.update_of_ne neq ..)
    rw [r]
    exact bound q hq i hi
  · intro q hq i hi eq
    have b := bound q hq i hi
    dsimp only at b
    rw [eq] at b
    have r : (h.cut x p).rank p + 1 = h.rank p := by
      simp [rank, Heap.cut, List.length_erase_of_mem ep.2]
      have pos : 0 < (h.children p).length := List.length_pos_of_mem ep.2
      omega
    omega

private structure Shape (h : Heap α) (exc : Option Nat := none) : Prop where
  forest : Forest h
  order : Ordered h exc
  marks : ∀ ⦃x⦄, x ∈ h.marked → x ∈ h.live ∧ h.parent x ≠ none

private theorem Shape.cut {h : Heap α} {x p : Nat} {exc : Option Nat}
    (s : Shape h exc) (hx : x ∈ h.live) (hp : h.parent x = some p)
    (he : exc = none ∨ exc = some x) : Shape (h.cut x p) (some p) ∧ Owes (h.cut x p) p := by
  obtain ⟨ordered, owes⟩ := s.order.cut s.forest hx hp he
  refine ⟨⟨s.forest.cut hx hp, ordered, ?_⟩, owes⟩
  intro y hy
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
  simpa [Heap.cut, hne] using s.marks hm

private theorem Shape.cascade {h : Heap α} {x : Nat} (s : Shape h (some x)) (owe : Owes h x)
    (hx : x ∈ h.live) : Shape (h.cascade x).1 := by
  rw [Heap.cascade]
  split
  · rename_i px
    refine ⟨s.forest, ?_, s.marks⟩
    intro p hp i hi
    dsimp only
    intro _
    apply s.order p hp i hi
    intro he
    have e := Option.some.inj he
    have par := (s.forest.edge.mp ⟨hp, List.getElem_mem hi⟩).2
    rw [e, px] at par
    contradiction
  · rename_i p px
    split
    · rename_i hm
      obtain ⟨shape, nextOwe⟩ := s.cut hx px (Or.inr rfl)
      exact shape.cascade nextOwe (s.forest.edge.mpr ⟨hx, px⟩).1
    · rename_i hm
      refine ⟨⟨s.forest.nodup, s.forest.edge, s.forest.acc⟩, ?_, ?_⟩
      · intro q hq i hi
        dsimp only
        intro _
        by_cases e : (h.children q)[i] = x
        · have old := owe q hq i hi e
          simpa [e, loss, hm, rank] using old
        · have old := s.order q hq i hi (by simp [e])
          simpa [loss, e, rank] using old
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨hx, by simp [px]⟩
        · exact s.marks hy
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private def Frontier (h : Heap α) (rs : List Nat) : Prop :=
  rs.Nodup ∧ ∀ x, x ∈ rs ↔ x ∈ h.live ∧ h.parent x = none

private theorem Frontier.perm {h : Heap α} {rs ts : List Nat} (f : Frontier h rs)
    (p : rs.Perm ts) : Frontier h ts :=
  ⟨p.nodup_iff.mp f.1, fun x => (p.mem_iff (a := x)).symm.trans (f.2 x)⟩

private theorem Frontier.cut {h : Heap α} {x p : Nat} (f : Frontier h h.roots)
    (hx : x ∈ h.live) (hp : h.parent x = some p) : Frontier (h.cut x p) (x :: h.roots) := by
  have notRoot : x ∉ h.roots := fun hr => by simpa [hp] using (f.2 x).mp hr
  refine ⟨List.nodup_cons.mpr ⟨notRoot, f.1⟩, fun y => ?_⟩
  by_cases e : y = x
  · subst y
    simp [Heap.cut, hx]
  · simp [Heap.cut, e, f.2]

private theorem Frontier.cascade {h : Heap α} {x : Nat} (f : Frontier h h.roots)
    (s : Forest h) (hx : x ∈ h.live) : Frontier (h.cascade x).1 (h.cascade x).1.roots := by
  rw [Heap.cascade]
  split
  · exact f
  · rename_i p hp
    split
    · exact (f.cut hx hp).cascade (s.cut hx hp) (s.edge.mpr ⟨hx, hp⟩).1
    · exact f
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private theorem cascade_root {h : Heap α} {x : Nat} :
    h.roots ⊆ (h.cascade x).1.roots := by
  rw [Heap.cascade]
  split
  · exact List.Subset.refl _
  · split
    · rename_i p _ hm
      intro y hy
      exact cascade_root (h := h.cut x p) (x := p) (List.mem_cons_of_mem _ hy)
    · exact List.Subset.refl _
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private theorem cascade_minimum {h : Heap α} {x : Nat} :
    (h.cascade x).1.minimum = h.minimum := by
  rw [Heap.cascade]
  split
  · rfl
  · split
    · rename_i p _ hm
      exact cascade_minimum (h := h.cut x p) (x := p)
    · rfl
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private theorem cheaper_mem [LinearOrder α] {key : Nat → α} {rs : List Nat} {a b : Option Nat}
    (ha : ∀ x ∈ a, x ∈ rs) (hb : ∀ x ∈ b, x ∈ rs) : ∀ x ∈ cheaper key a b, x ∈ rs := by
  cases a <;> cases b <;> simp_all [cheaper]
  split <;> simp_all

private theorem cheaper_none [LinearOrder α] {key : Nat → α} {a b : Option Nat} :
    cheaper key a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [cheaper]
  split <;> simp

private theorem Forest.no_cycle {h : Heap α} (f : Forest h) (x : Nat) :
    ¬ Relation.TransGen (Edge h) x x := by
  induction (f.acc x).transGen with
  | intro y _ ih => exact fun hy => ih y hy hy

private theorem Forest.reaches_root {h : Heap α} (f : Forest h) {x : Nat} (hx : x ∈ h.live) :
    ∃ r ∈ h.live, h.parent r = none ∧ Relation.ReflTransGen (Edge h) x r := by
  classical
  let ancestors (y : Nat) := h.live.filter fun z => Relation.ReflTransGen (Edge h) y z
  suffices ∀ k : Nat, ∀ y ∈ h.live, (ancestors y).card = k →
      ∃ r ∈ h.live, h.parent r = none ∧ Relation.ReflTransGen (Edge h) y r by
    exact this _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy card
    cases hp : h.parent y with
    | none => exact ⟨y, hy, hp, .refl⟩
    | some p =>
      have ep := f.edge.mpr ⟨hy, hp⟩
      have lt : (ancestors p).card < (ancestors y).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro z hz
          obtain ⟨hz, path⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz, path.head ep⟩
        · intro eq
          have hy' : y ∈ ancestors y := Finset.mem_filter.mpr ⟨hy, .refl⟩
          have path := (Finset.mem_filter.mp (eq ▸ hy' : y ∈ ancestors p)).2
          exact f.no_cycle y (show Relation.TransGen (Edge h) y y from
            (show ∀ {z}, Relation.ReflTransGen (Edge h) p z → Relation.TransGen (Edge h) y z by
              intro z path
              induction path with
              | refl => exact .single ep
              | tail _ edge ih => exact ih.tail edge) path)
      obtain ⟨r, hr, par, path⟩ := ih _ (lt.trans_eq card) p ep.1 rfl
      exact ⟨r, hr, par, path.head ep⟩

private def HeapOrder [LE α] (h : Heap α) : Prop :=
  ∀ ⦃y x⦄, Edge h y x → h.key x ≤ h.key y

private theorem path_order [Preorder α] {h : Heap α} (ord : HeapOrder h) {x r : Nat}
    (path : Relation.ReflTransGen (Edge h) x r) : h.key r ≤ h.key x := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact (ord edge).trans ih

private theorem cheaper_le [LinearOrder α] {key : Nat → α} {a b : Option Nat} {x : Nat}
    (hx : x ∈ a ∨ x ∈ b) : ∃ z ∈ cheaper key a b, key z ≤ key x := by
  have known {a : Option Nat} (hm : x ∈ a) : ∃ z ∈ a, key z ≤ key x := ⟨x, hm, le_rfl⟩
  cases a with
  | none => exact known (hx.resolve_left (by simp))
  | some a =>
    cases b with
    | none => exact known (hx.resolve_right (by simp))
    | some b =>
      by_cases lt : key b < key a
      · rw [cheaper, ite_eq_left lt]
        refine ⟨b, by simp, ?_⟩
        rcases hx with ha | hb
        · rw [← Option.some.inj ha]
          exact lt.le
        · rw [← Option.some.inj hb]
      · rw [cheaper, ite_eq_right lt]
        refine ⟨a, by simp, ?_⟩
        rcases hx with ha | hb
        · rw [← Option.some.inj ha]
        · rw [← Option.some.inj hb]
          exact le_of_not_gt lt

private structure Valid [LE α] (h : Heap α) : Prop where
  shape : Shape h
  roots : Frontier h h.roots
  cached : ∀ x ∈ h.minimum, x ∈ h.roots
  noMin : h.minimum = none → h.roots = []
  keys : HeapOrder h
  minKey : ∀ z ∈ h.minimum, ∀ y ∈ h.live, h.key z ≤ h.key y

private theorem Valid.empty [LE α] (dummy : α) : Valid (Heap.empty dummy) := by
  refine ⟨⟨Forest.empty dummy, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [Heap.empty, Ordered, HeapOrder, Edge]

private theorem cut_edge {h : Heap α} (f : Forest h) {x p : Nat}
    (hx : x ∈ h.live) (hp : h.parent x = some p) {y q : Nat}
    (e : Edge (h.cut x p) y q) : Edge h y q ∧ y ≠ x := by
  have fe := ((f.cut hx hp).edge.mp e).2
  have ny : y ≠ x := by
    intro he
    subst y
    simp [Heap.cut] at fe
  exact ⟨f.edge.mpr ⟨e |> (f.cut hx hp).edge.mp |>.1, by
    simpa [Heap.cut, ny] using fe⟩, ny⟩

private theorem cascade_frame {h : Heap α} {x : Nat} (f : Forest h) (hx : x ∈ h.live) :
    let g := (h.cascade x).1
    g.live = h.live ∧ g.key = h.key ∧ ∀ ⦃y q⦄, Edge g y q → Edge h y q := by
  rw [Heap.cascade]
  split
  · exact ⟨rfl, rfl, fun {y q} e => e⟩
  · rename_i p hp
    split
    · obtain ⟨live, key, edges⟩ := cascade_frame (f.cut hx hp) (f.edge.mpr ⟨hx, hp⟩).1
      exact ⟨live, key, fun {y q} e => (cut_edge f hx hp (edges e)).1⟩
    · exact ⟨rfl, rfl, fun {y q} e => e⟩
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private theorem min_none_live [LE α] {h : Heap α} (v : Valid h) (he : h.minimum = none) :
    h.live = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, par, _⟩ := v.shape.forest.reaches_root hx
  have e := (v.roots.2 r).mpr ⟨hr, par⟩
  simp [v.noMin he] at e

private theorem Valid.insert [LinearOrder α] {h : Heap α} {x : Nat} (v : Valid h)
    (k : α) (fresh : x ∉ h.live) : Valid (h.insert x k) := by
  refine ⟨⟨v.shape.forest.insert k fresh, v.shape.order.insert k v.shape.forest fresh, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have old := v.shape.marks hy
    have ne := ne_of_mem_of_not_mem old.1 fresh
    simpa [Heap.insert, ne] using old
  · exact List.nodup_cons.mpr ⟨fun hm => fresh ((v.roots.2 x).mp hm).1, v.roots.1⟩
  · intro y
    by_cases e : y = x
    · subst y
      simp [Heap.insert]
    · simp [Heap.insert, e, v.roots.2]
  · exact cheaper_mem (fun y hy => List.mem_cons_of_mem _ (v.cached y hy))
      (by simp [Heap.insert])
  · simp [Heap.insert, cheaper_none]
  · intro y p he
    have pNe : p ≠ x := by
      intro eq
      subst p
      simp [Edge, Heap.insert] at he
    have old : Edge h y p := by simpa [Edge, Heap.insert, pNe] using he
    have yNe := ne_of_mem_of_not_mem (v.shape.forest.edge.mp old).1 fresh
    simpa [Heap.insert, pNe, yNe] using v.keys old
  · intro z hz y hy
    rcases Finset.mem_insert.mp hy with eq | hy
    · subst y
      obtain ⟨r, hr, le⟩ := cheaper_le (key := (h.insert x k).key) (a := h.minimum)
        (b := some x) (x := x) (Or.inr (by simp))
      have e : z = r := Option.some.inj (hz.symm.trans hr)
      exact e ▸ le
    · have hm : h.minimum ≠ none := fun e => by simp [min_none_live v e] at hy
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hm
      have rLive := (v.roots.2 r).mp (v.cached r hr)
      obtain ⟨t, ht, le⟩ := cheaper_le (key := (h.insert x k).key) (a := h.minimum)
        (b := some x) (x := r) (Or.inl hr)
      have e : z = t := Option.some.inj (hz.symm.trans ht)
      apply (show (h.insert x k).key z ≤ (h.insert x k).key r from e ▸ le).trans
      simpa [Heap.insert, ne_of_mem_of_not_mem rLive.1 fresh, ne_of_mem_of_not_mem hy fresh]
        using v.minKey r hr y hy

private theorem Valid.meld [LinearOrder α] {h g : Heap α} (v : Valid h) (vg : Valid g)
    (sep : Disjoint h.live g.live) : Valid (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  let out := h.meld g
  have leftKey {x : Nat} (hx : x ∈ h.live) : out.key x = h.key x := by simp [out, Heap.meld, hx]
  have rightKey {x : Nat} (hx : x ∈ g.live) : out.key x = g.key x := by
    simp [out, Heap.meld, show x ∉ h.live from fun hh => disj hh hx]
  refine ⟨⟨v.shape.forest.meld vg.shape.forest sep,
    v.shape.order.meld vg.shape.order v.shape.forest vg.shape.forest
      (fun _ hx => (v.shape.marks hx).1) (fun _ hx => (vg.shape.marks hx).1) sep, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hx' := v.shape.marks hx
      simp [Heap.meld, hx'.1, hx'.2]
    · have hx' := vg.shape.marks hx
      simp [Heap.meld, hx'.1, hx'.2, show x ∉ h.live from fun hm => disj hm hx'.1]
  · rw [show (h.meld g).roots = h.roots ++ g.roots from rfl, List.nodup_append]
    exact ⟨v.roots.1, vg.roots.1, fun x hx y hy e =>
      disj ((v.roots.2 x).mp hx).1 (e ▸ ((vg.roots.2 y).mp hy).1)⟩
  · intro x
    by_cases hx : x ∈ h.live
    · simp [Heap.meld, v.roots.2, vg.roots.2, hx, show x ∉ g.live from fun hg => disj hx hg]
    · simp [Heap.meld, v.roots.2, vg.roots.2, hx]
  · exact cheaper_mem (fun y hy => List.mem_append_left _ (v.cached y hy))
      (fun y hy => List.mem_append_right _ (vg.cached y hy))
  · intro he
    obtain ⟨hh, hg⟩ := cheaper_none.mp he
    simp [Heap.meld, v.noMin hh, vg.noMin hg]
  · intro y x he
    by_cases hx : x ∈ h.live
    · have old : Edge h y x := ⟨hx, by simpa [out, Heap.meld, hx] using he.2⟩
      rw [leftKey hx, leftKey (v.shape.forest.edge.mp old).1]
      exact v.keys old
    · have old : Edge g y x := ⟨(Finset.mem_union.mp he.1).resolve_left hx, by
        simpa [out, Heap.meld, hx] using he.2⟩
      rw [rightKey old.1, rightKey (vg.shape.forest.edge.mp old).1]
      exact vg.keys old
  · intro z hz y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have mn : h.minimum ≠ none := fun e => by simp [min_none_live v e] at hy
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp mn
      obtain ⟨t, ht, le⟩ := cheaper_le (key := out.key) (a := h.minimum) (b := g.minimum)
        (Or.inl hr)
      have eq := Option.some.inj (ht.symm.trans hz)
      rw [← eq]
      apply le.trans
      rw [leftKey ((v.roots.2 r).mp (v.cached r hr)).1, leftKey hy]
      exact v.minKey r hr y hy
    · have mn : g.minimum ≠ none := fun e => by simp [min_none_live vg e] at hy
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp mn
      obtain ⟨t, ht, le⟩ := cheaper_le (key := out.key) (a := h.minimum) (b := g.minimum)
        (Or.inr hr)
      have eq := Option.some.inj (ht.symm.trans hz)
      rw [← eq]
      apply le.trans
      rw [rightKey ((vg.roots.2 r).mp (vg.cached r hr)).1, rightKey hy]
      exact vg.minKey r hr y hy

private theorem Valid.decrease [LinearOrder α] {h : Heap α} (v : Valid h) {x : Nat}
    (hx : x ∈ h.live) (k : α) (lower : k ≤ h.key x) : Valid (h.decrease x k).1 := by
  let key' := Function.update h.key x k
  let a : Heap α := { h with key := key', minimum := cheaper key' h.minimum (some x) }
  have sa : Shape a := ⟨⟨v.shape.forest.nodup, v.shape.forest.edge, v.shape.forest.acc⟩,
    v.shape.order, v.shape.marks⟩
  have fa : Frontier a a.roots := v.roots
  have ma : a.minimum ≠ none := by simp [a, cheaper_none]
  have cacheA (hr : x ∈ h.roots) : ∀ y ∈ a.minimum, y ∈ a.roots :=
    cheaper_mem v.cached (by simpa using hr)
  have keysA {y q : Nat} (edge : Edge h y q) (ok : y = x → h.key q ≤ k) : a.key q ≤ a.key y := by
    have ne : y ≠ q := fun e => v.shape.forest.not_self q (e ▸ edge)
    by_cases ye : y = x
    · subst y
      simpa [a, key', ne.symm] using ok rfl
    · by_cases qe : q = x
      · subst q
        exact (by simpa [a, key', ye] using lower.trans (v.keys edge) : a.key x ≤ a.key y)
      · simpa [a, key', qe, ye] using v.keys edge
  have minA : ∀ z ∈ a.minimum, ∀ y ∈ a.live, a.key z ≤ a.key y := by
    intro z hz y hy
    by_cases e : y = x
    · subst y
      obtain ⟨r, hr, le⟩ := cheaper_le (key := a.key) (a := h.minimum) (b := some x)
        (x := x) (Or.inr (by simp))
      have eq : z = r := Option.some.inj (hz.symm.trans hr)
      exact eq ▸ le
    · have mn : h.minimum ≠ none := fun hn => by simp [min_none_live v hn, a] at hy
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp mn
      obtain ⟨t, ht, le⟩ := cheaper_le (key := a.key) (a := h.minimum) (b := some x) (Or.inl hr)
      have eq : z = t := Option.some.inj (hz.symm.trans ht)
      apply (show a.key z ≤ a.key r from eq ▸ le).trans
      by_cases re : r = x
      · subst r
        simpa [a, key', e] using lower.trans (v.minKey x hr y hy)
      · simpa [a, key', re, e] using v.minKey r hr y hy
  unfold Heap.decrease
  change Valid (match h.parent x with
    | none => (a, 0)
    | some p => if k < h.key p then
        let (a', c) := (a.cut x p).cascade p
        (a', c + 1)
      else (a, 0)).1
  split
  · rename_i hp
    refine ⟨sa, fa, cacheA ((v.roots.2 x).mpr ⟨hx, hp⟩), fun e => (ma e).elim, ?_, minA⟩
    intro y q edge
    apply keysA edge
    intro eq
    have par := (v.shape.forest.edge.mp edge).2
    simp [eq, hp] at par
  · rename_i p hp
    split
    · obtain ⟨s, owe⟩ := sa.cut hx hp (Or.inl rfl)
      have f := fa.cut hx hp
      have ph := (sa.forest.edge.mpr ⟨hx, hp⟩).1
      have pm : ((a.cut x p).cascade p).1.minimum = a.minimum := cascade_minimum
      have ⟨pl, pk, pe⟩ := cascade_frame s.forest ph
      refine ⟨s.cascade owe ph, f.cascade s.forest ph, ?_, fun e => (ma (pm ▸ e)).elim, ?_, ?_⟩
      · rw [pm]
        apply cheaper_mem
        · exact fun y hy => cascade_root (List.mem_cons_of_mem _ (v.cached y hy))
        · intro y hy
          have eq : x = y := by simpa using hy
          exact cascade_root (eq ▸ List.mem_cons_self ..)
      · intro y q edge
        obtain ⟨old, ny⟩ := cut_edge sa.forest hx hp (pe edge)
        rw [pk]
        exact keysA old (fun e => (ny e).elim)
      · intro z hz y hy
        rw [pm] at hz
        rw [pl] at hy
        rw [pk]
        exact minA z hz y hy
    · rename_i ge
      refine ⟨sa, fa, ?_, fun e => (ma e).elim, ?_, minA⟩
      · intro y hy
        have he : h.minimum ≠ none := fun hn => by simp [min_none_live v hn] at hx
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp he
        rw [show a.minimum = cheaper key' h.minimum (some x) from rfl, hz, cheaper] at hy
        split at hy
        · rename_i less
          have rootMin := v.minKey z hz p (v.shape.forest.edge.mpr ⟨hx, hp⟩).1
          have ne : z ≠ x := fun e => by
            have := (v.roots.2 z).mp (v.cached z (by simp [hz]))
            simp [e, hp] at this
          have check : k < h.key z := by simpa [key', ne] using less
          exact False.elim (ge (check.trans_le rootMin))
        · have eq : z = y := by simpa using hy
          exact eq ▸ v.cached z (by simp [hz])
      · intro y q edge
        apply keysA edge
        intro eq
        have par := (v.shape.forest.edge.mp edge).2
        rw [eq, hp] at par
        rw [← Option.some.inj par]
        exact le_of_not_gt ge

private def promote (h : Heap α) (y : Nat) : Heap α :=
  { h with parent := Function.update h.parent y none, marked := h.marked.erase y }

private def removeRoot (h : Heap α) (x : Nat) : Heap α :=
  (h.children x).foldl promote { h with
    live := h.live.erase x
    children := Function.update h.children x []
    roots := []
    minimum := none }

private theorem promote_fields (h : Heap α) (cs : List Nat) :
    let g := cs.foldl promote h
    g.live = h.live ∧ g.key = h.key ∧ g.children = h.children ∧
      (∀ y, g.parent y = if y ∈ cs then none else h.parent y) ∧
      (∀ y, y ∈ g.marked ↔ y ∈ h.marked ∧ y ∉ cs) := by
  induction cs generalizing h with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨hl, hk, hc, hp, hm⟩ := ih (promote h a)
    refine ⟨hl, hk, hc, ?_, ?_⟩
    · intro y
      rw [List.foldl_cons, hp]
      by_cases e : y = a <;> by_cases he : y ∈ cs <;> simp [promote, e, he]
    · intro y
      rw [List.foldl_cons, hm]
      simp only [promote, Finset.mem_erase, List.mem_cons]
      tauto

private theorem removeRoot_fields (h : Heap α) (x : Nat) :
    let g := removeRoot h x
    g.live = h.live.erase x ∧ g.key = h.key ∧ g.children = Function.update h.children x [] ∧
      (∀ y, g.parent y = if y ∈ h.children x then none else h.parent y) ∧
      (∀ y, y ∈ g.marked ↔ y ∈ h.marked ∧ y ∉ h.children x) :=
  promote_fields { h with
    live := h.live.erase x
    children := Function.update h.children x []
    roots := []
    minimum := none } (h.children x)

private theorem removeRoot_valid [LE α] {h : Heap α} (v : Valid h) {x : Nat} (xr : x ∈ h.roots) :
    let g := removeRoot h x
    Shape g ∧ HeapOrder g ∧ Frontier g (h.children x ++ h.roots.erase x) := by
  let g := removeRoot h x
  obtain ⟨live, key, children, parent, marked⟩ := removeRoot_fields h x
  have ⟨xl, xp⟩ := (v.roots.2 x).mp xr
  have rootNotChild {y : Nat} (hy : y ∈ h.roots) : y ∉ h.children x := by
    intro he
    have := (v.shape.forest.edge.mp ⟨xl, he⟩).2
    rw [((v.roots.2 y).mp hy).2] at this
    contradiction
  have edgeEq {a b : Nat} : Edge g a b ↔ Edge h a b ∧ b ≠ x := by
    change b ∈ g.live ∧ a ∈ g.children b ↔ _
    rw [live, children]
    by_cases e : b = x
    · simp [e]
    · simp [Edge, e]
  have parentNone {a : Nat} (ha : a ∈ h.live) : g.parent a = none ↔
      a ∈ h.children x ∨ h.parent a = none := by
    rw [parent]
    by_cases e : a ∈ h.children x <;> simp [e]
  refine ⟨⟨⟨?_, ?_, edge_mono_acc v.shape.forest (fun e => (edgeEq.mp e).1)⟩, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro a ha
    rw [live] at ha
    rw [children, Function.update_of_ne (Finset.mem_erase.mp ha).1]
    exact v.shape.forest.nodup a (Finset.mem_erase.mp ha).2
  · intro a b
    rw [edgeEq, v.shape.forest.edge]
    rw [live, parent]
    by_cases he : a ∈ h.children x
    · have px := (v.shape.forest.edge.mp ⟨xl, he⟩).2
      simp [he, px, and_assoc, eq_comm]
    · by_cases ae : a = x
      · subst a
        simp [xp]
      · by_cases ha : a ∈ h.live
        · have hn : h.parent a = some b → b ≠ x := by
            intro eq e
            subst b
            exact he (v.shape.forest.edge.mpr ⟨ha, eq⟩).2
          simp only [he, ite_false, Finset.mem_erase, ha, true_and]
          tauto
        · simp [he, ae, ha]
  · intro b hb
    have ⟨bnx, bl⟩ := Finset.mem_erase.mp (live ▸ hb)
    have eq : g.children b = h.children b := by rw [children, Function.update_of_ne bnx]
    rw [eq]
    intro i hi
    dsimp only
    intro _
    have ed : Edge h (h.children b)[i] b := ⟨bl, List.getElem_mem hi⟩
    have par := (v.shape.forest.edge.mp ed).2
    have anx : (h.children b)[i] ≠ x := by
      intro e
      simp [e, xp] at par
    have anc : (h.children b)[i] ∉ h.children x := fun hm =>
      bnx (Option.some.inj (par.symm.trans (v.shape.forest.edge.mp ⟨xl, hm⟩).2))
    have rk : g.rank (h.children b)[i] = h.rank (h.children b)[i] := by
      unfold rank
      rw [children, Function.update_of_ne anx]
    have los : loss g (h.children b)[i] = loss h (h.children b)[i] := by
      unfold loss
      have ch := (marked (h.children b)[i]).trans (and_iff_left anc)
      change (if (h.children b)[i] ∈ (removeRoot h x).marked then 1 else 0) = _
      simp only [ch]
    rw [rk, los]
    exact v.shape.order b bl i hi (by simp)
  · intro a ha
    obtain ⟨old, anc⟩ := (marked a).mp ha
    have old := v.shape.marks old
    have anx : a ≠ x := fun e => old.2 (e ▸ xp)
    rw [live, parent]
    exact ⟨Finset.mem_erase.mpr ⟨anx, old.1⟩, by simpa [anc] using old.2⟩
  · intro a b e
    rw [key]
    exact v.keys (edgeEq.mp e).1
  · apply List.nodup_append.mpr
    exact ⟨v.shape.forest.nodup x xl, v.roots.1.sublist List.erase_sublist,
      fun a ha b hb eq => rootNotChild (List.erase_subset hb) (eq ▸ ha)⟩
  · intro a
    rw [List.mem_append, List.Nodup.mem_erase_iff v.roots.1, v.roots.2, live, Finset.mem_erase]
    constructor
    · rintro (hc | ⟨ne, hl, hr⟩)
      · exact ⟨⟨fun e => rootNotChild xr (e ▸ hc), v.shape.forest.child_live xl hc⟩,
          by simp [parent, hc]⟩
      · exact ⟨⟨ne, hl⟩, (parentNone hl).mpr (Or.inr hr)⟩
    · rintro ⟨⟨ne, hl⟩, par⟩
      exact ((parentNone hl).mp par).imp_right (fun hp => ⟨ne, hl, hp⟩)

open Relation

private theorem Forest.parent_unique {h : Heap α} (f : Forest h) {a b c : Nat}
    (ab : Edge h a b) (ac : Edge h a c) : b = c :=
  Option.some.inj ((f.edge.mp ab).2.symm.trans (f.edge.mp ac).2)

private theorem comparable_paths {h : Heap α} (f : Forest h) {a b : Nat}
    (ab : ReflTransGen (Edge h) a b) : ∀ {c}, ReflTransGen (Edge h) a c →
    ReflTransGen (Edge h) b c ∨ ReflTransGen (Edge h) c b := by
  induction ab using ReflTransGen.head_induction_on with
  | refl => exact fun ac => Or.inl ac
  | @head a d ad db ih =>
    intro c ac
    rcases ac.cases_head with eq | ⟨e, ae, ec⟩
    · exact Or.inr (eq ▸ db.head ad)
    · have eq := f.parent_unique ad ae
      subst e
      exact ih ec

private theorem path_edge_trans {r : Nat → Nat → Prop} {a b c : Nat}
    (ab : ReflTransGen r a b) (bc : r b c) : TransGen r a c := by
  induction ab using ReflTransGen.head_induction_on with
  | refl => exact .single bc
  | head hb _ ih => exact ih.head hb

private theorem sibling_path {h : Heap α} (f : Forest h) {a b x : Nat}
    (ax : Edge h a x) (bx : Edge h b x) (ab : ReflTransGen (Edge h) a b) : a = b := by
  rcases ab.cases_head with eq | ⟨y, ay, yb⟩
  · exact eq
  · have eq := f.parent_unique ax ay
    subst y
    exact (f.no_cycle x (path_edge_trans yb bx)).elim

private theorem tree_sum_mem {cs : List (FibonacciTree Nat)} {y : Nat} :
    y ∈ (cs.map FibonacciTree.elements).sum ↔ ∃ t ∈ cs, y ∈ t.elements := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [Multiset.mem_add, ih, or_and_right, exists_or]

private theorem tree_sum_nodup {cs : List (FibonacciTree Nat)}
    (each : ∀ t ∈ cs, t.elements.Nodup)
    (sep : cs.Pairwise (fun t u => Disjoint t.elements u.elements)) :
    (cs.map FibonacciTree.elements).sum.Nodup := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    simp only [List.map_cons, List.sum_cons, Multiset.nodup_add]
    refine ⟨each c (by simp), ih (fun t ht => each t (by simp [ht])) tail, ?_⟩
    apply Multiset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨t, ht, hm⟩ := tree_sum_mem.mp hy'
    exact Multiset.disjoint_left.mp (head t ht) hy hm

-- We construct the view by well-founded recursion on child edges. Unique parents and
-- acyclicity then rule out shared addresses, both between siblings and at the root.
private theorem Forest.view {h : Heap α} (f : Forest h) {x : Nat} (hx : x ∈ h.live) :
    ∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
      ∀ y ∈ t.elements, y ∈ h.live ∧ ReflTransGen (Edge h) y x := by
  classical
  induction f.acc x with
  | intro x _ ih =>
    have trees (y : Nat) (hy : y ∈ h.children x) := ih y ⟨hx, hy⟩ (f.child_live hx hy)
    choose t ht hr hn hm using trees
    let cs := (h.children x).attach.map fun y => t y.1 y.2
    have fields : cs.map FibonacciTree.root = h.children x := by
      simp [cs, List.map_map, Function.comp_def, hr]
    have below : ∀ c ∈ cs, h.View c := by
      intro c hc
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hc
      exact ht y hy
    have props {c : FibonacciTree Nat} (hc : c ∈ cs) :
        Edge h c.root x ∧ c.elements.Nodup ∧ ∀ y ∈ c.elements,
          y ∈ h.live ∧ ReflTransGen (Edge h) y c.root := by
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hc
      simp only [hr]
      exact ⟨⟨hx, hy⟩, hn y hy, hm y hy⟩
    have sep : cs.Pairwise (fun c d => Disjoint c.elements d.elements) := by
      have pd : cs.Pairwise (fun c d => c.root ≠ d.root) := by
        rw [← List.pairwise_map]
        exact fields ▸ f.nodup x hx
      apply pd.imp_of_mem
      intro c d hc hd ne
      apply Multiset.disjoint_left.mpr
      intro y hy hy'
      have pc := props hc
      have pd := props hd
      rcases comparable_paths f (pc.2.2 y hy).2 (pd.2.2 y hy').2 with hcd | hdc
      · exact ne (sibling_path f pc.1 pd.1 hcd)
      · exact ne (sibling_path f pd.1 pc.1 hdc).symm
    refine ⟨.node cs.length x cs, .node fields below, rfl, ?_, ?_⟩
    · rw [FibonacciTree.elements, Multiset.nodup_cons]
      refine ⟨?_, tree_sum_nodup (fun c hc => (props hc).2.1) sep⟩
      intro hx'
      obtain ⟨c, hc, hr⟩ := tree_sum_mem.mp hx'
      exact f.no_cycle x (path_edge_trans ((props hc).2.2 x hr).2 (props hc).1)
    · intro y hy
      rw [FibonacciTree.elements, Multiset.mem_cons] at hy
      rcases hy with eq | hy
      · subst y
        exact ⟨hx, .refl⟩
      · obtain ⟨c, hc, hy⟩ := tree_sum_mem.mp hy
        obtain ⟨live, path⟩ := (props hc).2.2 y hy
        exact ⟨live, path.tail (props hc).1⟩

private theorem loss_le_one (h : Heap α) (x : Nat) : loss h x ≤ 1 := by
  unfold loss
  split <;> omega

private theorem Shape.subtree {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    ∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
      (∀ y ∈ t.elements, y ∈ h.live) ∧ Nat.fib (h.rank x + 2) ≤ t.elements.card := by
  obtain ⟨t, v, eq, nd, live⟩ := s.forest.view hx
  refine ⟨t, v, eq, nd, fun y hy => (live y hy).1, ?_⟩
  rw [← eq]
  apply v.fib_le_card
  intro y hy i hi
  have ord := s.order y (live y hy).1 i hi (by simp)
  have small := loss_le_one h (h.children y)[i]
  omega

private theorem Shape.fib_bound {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    Nat.fib (h.rank x + 2) ≤ h.live.card := by
  obtain ⟨t, _, _, nd, live, fib⟩ := s.subtree hx
  apply fib.trans
  rw [← Multiset.toFinset_card_of_nodup nd]
  exact Finset.card_le_card fun y hy => live y (Multiset.mem_toFinset.mp hy)

private theorem golden_pow_le_fib (k : Nat) : Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [show Nat.fib (1 + 2) = 2 by decide]
    simpa using Real.goldenRatio_lt_two.le
  | more k h₀ h₁ =>
    rw [Nat.fib_add_two (n := k + 2), Nat.cast_add]
    have eq := Real.goldenRatio_pow_sub_goldenRatio_pow k
    linarith

private theorem Shape.rank_le_log {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    h.rank x ≤ 2 * h.live.card.log2 + 1 := by
  have nonzero : h.live.card ≠ 0 := (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have squared : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have powle : (2 : ℝ) ^ (h.rank x / 2) ≤ (h.live.card : ℝ) := calc
    _ ≤ (Real.goldenRatio ^ 2) ^ (h.rank x / 2) := by gcongr
    _ = Real.goldenRatio ^ (2 * (h.rank x / 2)) := (pow_mul ..).symm
    _ ≤ Real.goldenRatio ^ h.rank x := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    _ ≤ (Nat.fib (h.rank x + 2) : ℝ) := golden_pow_le_fib _
    _ ≤ (h.live.card : ℝ) := by exact_mod_cast s.fib_bound hx
  have d : h.rank x / 2 ≤ h.live.card.log2 := (Nat.le_log2 nonzero).mpr (by exact_mod_cast powle)
  omega

-- The physical root list is empty while consolidating. `Frontier` instead tracks the
-- pending handles and occupied bins, so two collision candidates are always distinct roots.
private structure WorkForest [LE α] (h : Heap α) : Prop where
  shape : Shape h
  order : HeapOrder h

private structure Frame (h s : Heap α) (changed : List Nat) : Prop where
  live : s.live = h.live
  key : s.key = h.key
  marks : s.marked ⊆ h.marked
  rank : ∀ z, z ∉ changed → s.rank z = h.rank z

private theorem Frame.refl (h : Heap α) (changed : List Nat) : Frame h h changed :=
  ⟨rfl, rfl, fun _ p => p, fun _ _ => rfl⟩

private theorem Frame.trans {h s t : Heap α} {ls ms ns : List Nat} (a : Frame h s ls)
    (b : Frame s t ms) (l : ls ⊆ ns) (m : ms ⊆ ns) : Frame h t ns :=
  ⟨b.live.trans a.live, b.key.trans a.key, fun _ hx => a.marks (b.marks hx),
    fun z hz => (b.rank z (fun h => hz (m h))).trans (a.rank z (fun h => hz (l h)))⟩

private theorem attach_spec [LinearOrder α] {h : Heap α} {x y : Nat} {rs : List Nat}
    (s : WorkForest h) (f : Frontier h (x :: y :: rs))
    (eq : h.rank y = h.rank x) (le : h.key x ≤ h.key y) :
    WorkForest (h.attach x y) ∧ Frontier (h.attach x y) (x :: rs) ∧
      Frame h (h.attach x y) [x, y] ∧ (h.attach x y).rank x = h.rank x + 1 := by
  have ⟨hx, px⟩ := (f.2 x).mp (by simp)
  have ⟨hy, py⟩ := (f.2 y).mp (by simp)
  have nx := (List.nodup_cons.mp f.1).1
  have hxy : x ≠ y := fun he => nx (by simp [he])
  have out : Forest (h.attach x y) := s.shape.forest.attach hx hy hxy px py
  refine ⟨⟨⟨out, s.shape.order.attach s.shape.forest hx hxy px py eq.symm, ?_⟩, ?_⟩,
    ⟨?_, ?_⟩, ⟨rfl, rfl, Finset.erase_subset _ _, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨ze, zm⟩ := Finset.mem_erase.mp hz
    simpa [Heap.attach, ze] using s.shape.marks zm
  · intro a b ed
    by_cases ae : a = y
    · subst a
      have pa := (out.edge.mp ed).2
      have eq := Option.some.inj (show some x = some b by simpa [Heap.attach] using pa)
      exact eq ▸ le
    · have old := (out.edge.mp ed).2
      exact s.order (s.shape.forest.edge.mpr ⟨(out.edge.mp ed).1, by
        simpa [Heap.attach, ae] using old⟩)
  · exact List.nodup_cons.mpr ⟨fun hm => nx (List.mem_cons_of_mem _ hm),
      (List.nodup_cons.mp (List.nodup_cons.mp f.1).2).2⟩
  · intro z
    by_cases ze : z = y
    · subst z
      have nrs := (List.nodup_cons.mp (List.nodup_cons.mp f.1).2).1
      simp [Heap.attach, hxy.symm, nrs]
    · have orig := f.2 z
      simp only [List.mem_cons, ze, false_or] at orig
      simpa [Heap.attach, ze] using orig
  · intro z hz
    have ze : z ≠ x := fun e => hz (by simp [e])
    simp [rank, Heap.attach, ze]
  · simp [rank, Heap.attach]

private theorem link_spec [LinearOrder α] {h : Heap α} {x y : Nat} {rs : List Nat}
    (s : WorkForest h) (f : Frontier h (x :: y :: rs)) (eq : h.rank x = h.rank y) :
    let (g, z) := h.link x y
    WorkForest g ∧ Frontier g (z :: rs) ∧ Frame h g [x, y] ∧
      g.rank z = h.rank x + 1 ∧ (z = x ∨ z = y) := by
  by_cases he : h.key x ≤ h.key y
  · simp only [Heap.link, ite_eq_left he]
    obtain ⟨ws, fs, fr, rk⟩ := attach_spec s f eq.symm he
    exact ⟨ws, fs, fr, rk, Or.inl trivial⟩
  · simp only [Heap.link, ite_eq_right he]
    obtain ⟨ws, fs, fr, rk⟩ := attach_spec s (f.perm (List.Perm.swap ..)) eq (le_of_not_ge he)
    refine ⟨ws, fs, ⟨fr.live, fr.key, fr.marks, ?_⟩, rk.trans (congrArg (· + 1) eq.symm),
      Or.inr trivial⟩
    intro z nz
    exact fr.rank z (by simpa [or_comm] using nz)

private def Fits (h : Heap α) (d : Nat) (bins : List (Option Nat)) : Prop :=
  ∀ i y, bins[i]? = some (some y) → h.rank y = d + i

private theorem Fits.nil (h : Heap α) (d : Nat) : Fits h d [] := by simp [Fits]

private theorem Fits.cons {h : Heap α} {d : Nat} {b : Option Nat} {bs : List (Option Nat)}
    (head : ∀ y, b = some y → h.rank y = d) (tail : Fits h (d + 1) bs) : Fits h d (b :: bs) := by
  intro i y eq
  cases i with
  | zero => exact head y (by simpa using eq)
  | succ i =>
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail i y (by simpa using eq)

private theorem Fits.tail {h : Heap α} {d : Nat} {b : Option Nat} {bs : List (Option Nat)}
    (f : Fits h d (b :: bs)) : Fits h (d + 1) bs := by
  intro i y eq
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using f (i + 1) y (by simpa using eq)

private theorem Fits.frame {h g : Heap α} {d : Nat} {bins : List (Option Nat)} {ls : List Nat}
    (f : Fits h d bins) (fr : Frame h g ls)
    (sep : ∀ z ∈ bins.filterMap id, z ∉ ls) : Fits g d bins := by
  intro i y eq
  have hm : y ∈ bins.filterMap id := List.mem_filterMap.mpr
    ⟨some y, List.mem_of_getElem? eq, rfl⟩
  rw [fr.rank y (sep y hm), f i y eq]

private theorem Fits.append {h : Heap α} {d : Nat} {xs ys : List (Option Nat)}
    (l : Fits h d xs) (r : Fits h (d + xs.length) ys) : Fits h d (xs ++ ys) := by
  intro i y eq
  rw [List.getElem?_append] at eq
  split at eq
  · exact l i y eq
  · have := r (i - xs.length) y eq
    omega

private theorem Fits.take {h : Heap α} {d k : Nat} {xs : List (Option Nat)}
    (f : Fits h d xs) : Fits h d (xs.take k) := by
  intro i y eq
  rw [List.getElem?_take] at eq
  split at eq
  · exact f i y eq
  · contradiction

private theorem Fits.drop {h : Heap α} {d k : Nat} {xs : List (Option Nat)}
    (f : Fits h d xs) : Fits h (d + k) (xs.drop k) := by
  intro i y eq
  rw [List.getElem?_drop] at eq
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using f (k + i) y eq

private theorem Fits.replicate_none (h : Heap α) (d k : Nat) :
    Fits h d (List.replicate k none) := by
  intro i y eq
  rw [List.getElem?_replicate] at eq
  split at eq <;> simp at eq

private theorem rankBound {h : Heap α} (s : Shape h) {R z : Nat} (hz : z ∈ h.live)
    (bound : 2 * h.live.card.log2 + 1 ≤ R) : h.rank z ≤ R := (s.rank_le_log hz).trans bound

private theorem carry_spec [LinearOrder α] {h : Heap α} {x : Nat} {bins : List (Option Nat)}
    {rest : List Nat} {d R : Nat} (s : WorkForest h)
    (f : Frontier h (x :: bins.filterMap id ++ rest))
    (rankX : h.rank x = d) (fits : Fits h d bins) (width : d + bins.length ≤ R + 1)
    (bound : 2 * h.live.card.log2 + 1 ≤ R) :
    let (g, out, cuts) := h.carry x bins
    WorkForest g ∧ Frontier g (out.filterMap id ++ rest) ∧
      Frame h g (x :: bins.filterMap id) ∧ Fits g d out ∧ d + out.length ≤ R + 1 ∧
      (out.filterMap id).length + cuts = (bins.filterMap id).length + 1 := by
  induction bins generalizing h x d with
  | nil =>
    have live := ((f.2 x).mp (by simp)).1
    have dr := rankX ▸ rankBound s.shape live bound
    simp only [Heap.carry]
    refine ⟨s, f, Frame.refl .., Fits.cons ?_ (Fits.nil h _), ?_, by simp⟩
    · intro y e
      exact (Option.some.inj e) ▸ rankX
    · simp
      omega
  | cons b bs ih =>
    cases b with
    | none =>
      simp only [Heap.carry]
      refine ⟨s, f, Frame.refl .., Fits.cons ?_ fits.tail, ?_, by simp⟩
      · intro y e
        exact (Option.some.inj e) ▸ rankX
      · simpa using width
    | some y =>
      have ry : h.rank y = d := by simpa using fits 0 y (by simp)
      have fy : Frontier h (x :: y :: (bs.filterMap id ++ rest)) := f
      cases lk : h.link x y with
      | mk g z =>
        have link := link_spec s fy (rankX.trans ry.symm)
        rw [lk] at link
        obtain ⟨sg, fg, fr, rz, chosen⟩ := link
        have sep : ∀ a ∈ bs.filterMap id, a ∉ [x, y] := by
          intro a ha hn
          rcases List.mem_cons.mp hn with e | e
          · subst a
            exact (List.nodup_cons.mp fy.1).1
              (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
          · have eq := List.mem_singleton.mp e
            subst a
            exact (List.nodup_cons.mp (List.nodup_cons.mp fy.1).2).1 (List.mem_append_left _ ha)
        have fgFit := fits.tail.frame fr sep
        have w' : d + 1 + bs.length ≤ R + 1 := by simp only [List.length_cons] at width; omega
        have b' : 2 * g.live.card.log2 + 1 ≤ R := fr.live ▸ bound
        have next := ih sg fg (rz.trans (congrArg (· + 1) rankX)) fgFit w' b'
        rw [Heap.carry, lk]
        cases run : g.carry z bs with
        | mk t tail =>
          obtain ⟨out, c⟩ := tail
          simp only [run] at next ⊢
          obtain ⟨st, ft, fr', fo, wo, co⟩ := next
          refine ⟨st, ft, fr.trans fr' ?_ ?_, Fits.cons (by simp) fo, ?_, ?_⟩
          · intro a ha
            change a ∈ x :: y :: bs.filterMap id
            rcases List.mem_cons.mp ha with e | he
            · exact List.mem_cons.mpr (Or.inl e)
            · exact List.mem_cons.mpr
                (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp he))))
          · intro a ha
            change a ∈ x :: y :: bs.filterMap id
            rcases List.mem_cons.mp ha with rfl | ha
            · rcases chosen with e | e
              · exact List.mem_cons.mpr (Or.inl e)
              · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e)))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
          · simp only [List.length_cons]
            omega
          · change (out.filterMap id).length + (c + 1) = (y :: bs.filterMap id).length + 1
            simp only [List.length_cons]
            omega

private theorem prefix_length (bins : List (Option Nat)) (d : Nat) :
    (bins.take d ++ List.replicate (d - bins.length) none).length = d := by
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

private theorem filter_empty_slots (k : Nat) :
    (List.replicate k (none : Option Nat)).filterMap id = [] := by
  simp

private theorem scan_spec [LinearOrder α] {h : Heap α} {bins : List (Option Nat)} {todo : List Nat}
    {R : Nat} (s : WorkForest h) (f : Frontier h (todo ++ bins.filterMap id))
    (fits : Fits h 0 bins) (width : bins.length ≤ R + 1) (bound : 2 * h.live.card.log2 + 1 ≤ R) :
    let (g, out, links) := h.scan bins todo
    WorkForest g ∧ Frontier g (out.filterMap id) ∧ g.live = h.live ∧ g.key = h.key ∧
      g.marked ⊆ h.marked ∧ out.length ≤ R + 1 ∧
      (out.filterMap id).length + links = todo.length + (bins.filterMap id).length := by
  induction todo generalizing h bins with
  | nil =>
    simpa [Heap.scan] using And.intro s (And.intro f width)
  | cons x xs ih =>
    let d := h.rank x
    let pre := bins.take d ++ List.replicate (d - bins.length) none
    let suf := bins.drop d
    have hp : pre.length = d := prefix_length bins d
    have fs : Fits h d suf := by simpa [suf] using fits.drop (k := d)
    have fp : Fits h 0 pre := fits.take.append (Fits.replicate_none h _ _)
    have dr : d ≤ R := rankBound s.shape ((f.2 x).mp (by simp)).1 bound
    have splitWidth : d + suf.length ≤ R + 1 := by simp only [suf, List.length_drop]; omega
    have parts : pre.filterMap id ++ suf.filterMap id = bins.filterMap id := by
      simp only [pre, suf, List.filterMap_append, filter_empty_slots, List.append_nil]
      rw [← List.filterMap_append, List.take_append_drop]
    have shuffled : Frontier h (x :: suf.filterMap id ++ (xs ++ pre.filterMap id)) := by
      apply f.perm
      apply List.Perm.cons
      change (xs ++ bins.filterMap id).Perm (suf.filterMap id ++ (xs ++ pre.filterMap id))
      rw [← parts, ← List.append_assoc]
      exact List.perm_append_comm
    have carried := carry_spec s shuffled (rfl : h.rank x = d) fs splitWidth bound
    change (let (g, out, links) :=
      let (a, tail, c) := h.carry x suf
      let (g, out, b) := a.scan (pre ++ tail) xs
      (g, out, c + b)
      WorkForest g ∧ Frontier g (out.filterMap id) ∧ g.live = h.live ∧ g.key = h.key ∧
        g.marked ⊆ h.marked ∧ out.length ≤ R + 1 ∧
        (out.filterMap id).length + links = (x :: xs).length + (bins.filterMap id).length)
    cases hc : h.carry x suf with
    | mk a tail =>
      obtain ⟨out, c⟩ := tail
      rw [hc] at carried
      obtain ⟨sa, fa, frame, fit, w, count⟩ := carried
      have preFrame : Fits a 0 pre := fp.frame frame (by
        intro z hz hz'
        rcases List.mem_cons.mp hz' with rfl | hz'
        · exact (List.nodup_cons.mp shuffled.1).1
            (List.mem_append_right _ (List.mem_append_right _ hz))
        · have hn := (List.nodup_append.mp (List.nodup_cons.mp shuffled.1).2).2.2
          exact hn z hz' z (List.mem_append_right _ hz) rfl)
      have wr : (pre ++ out).length ≤ R + 1 := by simpa [hp] using w
      have fr : Frontier a (xs ++ (pre ++ out).filterMap id) := by
        apply fa.perm
        simpa only [List.filterMap_append, List.append_assoc] using
          (List.perm_append_comm (l₁ := out.filterMap id) (l₂ := xs ++ pre.filterMap id))
      have fn : Fits a 0 (pre ++ out) := preFrame.append (by simpa [hp] using fit)
      have next := ih sa fr fn wr (frame.live ▸ bound)
      cases hs : a.scan (pre ++ out) xs with
      | mk g tail =>
        obtain ⟨out', c'⟩ := tail
        rw [hs] at next
        obtain ⟨sg, fg, live, key, marks, wo, count'⟩ := next
        simp only [hs]
        refine ⟨sg, fg, live.trans frame.live, key.trans frame.key,
          fun _ hz => frame.marks (marks hz), wo, ?_⟩
        have np := congrArg List.length parts
        simp only [List.filterMap_append, List.length_append] at np count'
        simp only [List.length_cons]
        omega

private theorem fold_min [LinearOrder α] (key : Nat → α) (rs : List Nat) (m : Option Nat) :
    let result := rs.foldl (fun m y => cheaper key m (some y)) m
    (∀ r ∈ result, r ∈ rs ∨ r ∈ m) ∧
      (result = none → rs = [] ∧ m = none) ∧
      (∀ r ∈ result, ∀ y, y ∈ rs ∨ y ∈ m → key r ≤ key y) := by
  induction rs generalizing m with
  | nil =>
    cases m <;> simp
  | cons x xs ih =>
    obtain ⟨mem, empty, min⟩ := ih (cheaper key m (some x))
    have cm : ∀ y ∈ cheaper key m (some x), y ∈ x :: xs ∨ y ∈ m := by
      intro y hy
      cases m with
      | none =>
        have eq : x = y := by simpa [cheaper] using hy
        exact Or.inl (eq ▸ List.mem_cons_self ..)
      | some z =>
        simp only [cheaper] at hy
        split at hy
        · have eq : x = y := by simpa using hy
          exact Or.inl (eq ▸ List.mem_cons_self ..)
        · exact Or.inr hy
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases mem r hr with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact cm _ h
    · intro he
      cases (cheaper_none.mp (empty he).2).2
    · intro r hr y hy
      rcases hy with hy | hy
      · rcases List.mem_cons.mp hy with eq | hy
        · subst y
          obtain ⟨z, hz, le⟩ := cheaper_le (key := key) (a := m) (b := some x) (x := x)
            (Or.inr (by simp))
          exact (min r hr z (Or.inr hz)).trans le
        · exact min r hr y (Or.inl hy)
      · obtain ⟨z, hz, le⟩ := cheaper_le (key := key) (a := m) (b := some x) (Or.inl hy)
        exact (min r hr z (Or.inr hz)).trans le

private theorem extract_some [LinearOrder α] {h : Heap α} (v : Valid h) {x : Nat}
    (minimum : h.minimum = some x) :
    Valid h.extract.1 ∧ h.extract.1.live.card + 1 = h.live.card ∧
      h.extract.2 + 4 * h.extract.1.potential ≤ 4 * h.potential + 20 * (1 + h.live.card.log2) := by
  have xr := v.cached x minimum
  have xl := ((v.roots.2 x).mp xr).1
  let s := removeRoot h x
  let pending := h.children x ++ h.roots.erase x
  let R := 2 * h.live.card.log2 + 1
  have ⟨ss, so, sf⟩ := removeRoot_valid v xr
  have ⟨sl, _, _, _, sm⟩ := removeRoot_fields h x
  have cs : s.live.card + 1 = h.live.card := by rw [sl, Finset.card_erase_add_one xl]
  have mono : s.live.card.log2 ≤ h.live.card.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have limit : 2 * s.live.card.log2 + 1 ≤ R := by dsimp [R]; omega
  have even := scan_spec (h := s) (R := R) (bins := []) (todo := pending) ⟨ss, so⟩
    (by simpa using sf) (Fits.nil s 0) (by simp) limit
  cases hs : s.scan [] pending with
  | mk g tail =>
    obtain ⟨bins, links⟩ := tail
    rw [hs] at even
    obtain ⟨sg, fg, live, _, marks, width, count⟩ := even
    let roots := bins.filterMap id
    let z := roots.foldl (fun m y => cheaper g.key m (some y)) none
    let out := { g with roots := roots, minimum := z }
    have eq : h.extract = (out,
        1 + (h.children x).length + 2 * pending.length + 2 * links + 2 * bins.length +
          roots.length) := by
      simp only [Heap.extract, minimum]
      change (let (g, bins, links) := s.scan [] pending
        let roots := bins.filterMap id
        let min := roots.foldl (fun m y => cheaper g.key m (some y)) none
        ({ g with roots := roots, minimum := min },
         1 + (h.children x).length + 2 * pending.length + 2 * links + 2 * bins.length +
           roots.length)) = _
      rw [hs]
    -- Restore the physical root list and cached minimum after the final bin scan.
    have ⟨mem, empty, least⟩ := fold_min g.key roots none
    have good : Valid out := by
      refine ⟨⟨⟨sg.shape.forest.nodup, sg.shape.forest.edge, sg.shape.forest.acc⟩,
        sg.shape.order, sg.shape.marks⟩, fg, ?_, ?_, sg.order, ?_⟩
      · intro r hr
        simpa using mem r hr
      · intro e
        exact (empty e).1
      · intro r hr y hy
        obtain ⟨a, ha, p, path⟩ := sg.shape.forest.reaches_root hy
        exact (least r hr a (Or.inl ((fg.2 a).mpr ⟨ha, p⟩))).trans (path_order sg.order path)
    have mk : out.marked.card ≤ h.marked.card :=
      Finset.card_le_card fun y hy => ((sm y).mp (marks hy)).1
    have rank := v.shape.rank_le_log xl
    have nr : roots.length ≤ bins.length := List.length_filterMap_le ..
    have pendingLen : pending.length + 1 = (h.children x).length + h.roots.length := by
      simp only [pending, List.length_append, List.length_erase_of_mem xr]
      have pos := List.length_pos_of_mem xr
      omega
    rw [eq]
    refine ⟨good, ?_, ?_⟩
    · change g.live.card + 1 = h.live.card
      rw [live]
      exact cs
    · -- Each collision eliminates one candidate, so `pending = roots + links`. Four credits
      -- per old root pay the linear scan and link charges; only promotions and bin width remain.
      change _ + 4 * (roots.length + 2 * out.marked.card) ≤ _
      rw [Heap.potential]
      change roots.length + links = pending.length + ([].filterMap id : List Nat).length at count
      simp only [List.filterMap_nil, List.length_nil, Nat.add_zero] at count
      change roots.length ≤ bins.length at nr
      change (h.children x).length ≤ 2 * h.live.card.log2 + 1 at rank
      change bins.length ≤ 2 * h.live.card.log2 + 1 + 1 at width
      omega

private theorem extract_none [LinearOrder α] {h : Heap α} (hm : h.minimum = none) :
    h.extract = (h, 1) := by simp [Heap.extract, hm]

private def charged [LinearOrder α] (h : Heap α) (op : Op α) : Nat :=
  match op with
  | .extractMin _ => if h.minimum = none then 0 else 1
  | _ => 0

private theorem decrease_live [LinearOrder α] {h : Heap α} (v : Valid h) {x : Nat}
    (hx : x ∈ h.live) (k : α) : (h.decrease x k).1.live = h.live := by
  let key' := Function.update h.key x k
  let s : Heap α := { h with key := key', minimum := cheaper key' h.minimum (some x) }
  have f : Forest s := ⟨v.shape.forest.nodup, v.shape.forest.edge, v.shape.forest.acc⟩
  unfold Heap.decrease
  dsimp only
  split
  · rfl
  · rename_i p hp
    split
    · exact (cascade_frame (f.cut hx hp) (f.edge.mpr ⟨hx, hp⟩).1).1
    · rfl

private theorem step_bounds [LinearOrder α] {h h' : Heap α} {op : Op α} {c : Nat}
    (v : Valid h) (step : Step h op h' c) :
    Valid h' ∧ h'.live.card + charged h op = h.live.card + op.insertions ∧
      c + 4 * h'.potential ≤ 4 * h.potential + 20 * (1 + charged h op * h.live.card.log2) := by
  cases step with
  | insert x k fresh =>
    refine ⟨v.insert k fresh, ?_, ?_⟩
    · simp [Heap.insert, charged, Op.insertions, Finset.card_insert_of_notMem fresh]
    · simp [Heap.insert, charged, Heap.potential]
      omega
  | decrease x k hx lower =>
    refine ⟨v.decrease hx k lower, ?_, ?_⟩
    · simp [decrease_live v hx k, charged, Op.insertions]
    · have := Heap.decrease_potential h x k
      simp only [charged, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      omega
  | findMin =>
    refine ⟨v, ?_, ?_⟩ <;> simp [charged, Op.insertions]
    omega
  | extractMin =>
    cases hm : h.minimum with
    | none =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [extract_none hm, hm, charged, Op.insertions, v]
      omega
    | some x =>
      simpa [charged, hm, Op.insertions] using extract_some v hm

private theorem step_allowance [LinearOrder α] {h h' : Heap α} {op : Op α} {c : Nat}
    (v : Valid h) (step : Step h op h' c) :
    c + 4 * h'.potential ≤ 4 * h.potential + 20 * op.allowance h.live.card := by
  apply (step_bounds v step).2.2.trans
  gcongr
  cases op with
  | extractMin =>
    simp only [charged, Op.allowance]
    split <;> simp
  | insert | decrease | findMin => simp [charged, Op.allowance]

private theorem meld_credit [LinearOrder α] {h g : Heap α} (v : Valid h) (vg : Valid g)
    (sep : Disjoint h.live g.live) : (h.meld g).potential = h.potential + g.potential := by
  apply Heap.potential_meld
  exact Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp sep (v.shape.marks a).1 (vg.shape.marks b).1

private theorem log2_mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right le

-- `q` counts just successful removals. A separate conservation law, rather than an
-- upper bound of `m` logarithmic charges, keeps the total logarithmic term at `n log₂ n`.
private theorem history_budget [LinearOrder α] {e : Bool} {h : Heap α} {m n w : Nat}
    (hist : History e h m n w) : Valid h ∧ ∃ q,
      h.live.card + q = n ∧ w + 4 * h.potential ≤ 20 * (m + q * n.log2) := by
  induction hist with
  | empty dummy => exact ⟨Valid.empty dummy, 0, by simp [Heap.empty, Heap.potential]⟩
  | @next h h' m n w c op past _ step ih =>
    obtain ⟨v, q, size, budget⟩ := ih
    obtain ⟨v', delta, b⟩ := step_bounds v step
    let n' := n + op.insertions
    let a := charged h op
    refine ⟨v', q + a, by omega, ?_⟩
    have hm : h.live.card ≤ n' := by dsimp [n']; omega
    have hn : n ≤ n' := by dsimp [n']; omega
    have qBound := Nat.mul_le_mul_left q (log2_mono hn)
    have aBound := Nat.mul_le_mul_left a (log2_mono hm)
    have q' : (q + a) * n'.log2 = q * n'.log2 + a * n'.log2 := Nat.add_mul ..
    change w + c + 4 * h'.potential ≤ 20 * (m + 1 + (q + a) * n'.log2)
    change c + 4 * h'.potential ≤ 4 * h.potential + 20 * (1 + a * h.live.card.log2) at b
    omega
  | @meld h g m n w m' n' w' _ _ _ sep ih ih' =>
    obtain ⟨v, q, size, budget⟩ := ih
    obtain ⟨vg, q', size', budget'⟩ := ih'
    refine ⟨v.meld vg sep, q + q', ?_, ?_⟩
    · change (h.live ∪ g.live).card + (q + q') = n + n'
      rw [Finset.card_union_of_disjoint sep]
      omega
    · rw [meld_credit v vg sep, Nat.add_mul]
      have hq := Nat.mul_le_mul_left q (log2_mono (show n ≤ n + n' by omega))
      have hg := Nat.mul_le_mul_left q' (log2_mono (show n' ≤ n + n' by omega))
      omega

/-- **Rank bound and amortized costs of marked Fibonacci heaps.** Starting from empty, for every
live node of rank `k`, its current children, indexed from zero in link order, have rank at least
`i - 1` at index `i`. Its subtree contains at least the `(k + 2)`-nd Fibonacci number of distinct
live nodes, at least the golden ratio to the power `k`. Thus `k` is at most the base-golden-ratio
logarithm of the live size. With four units per root-plus-twice-marks credit, insertion, meld,
cached minimum lookup and decrease-key have bounded amortized work; extraction from size `s`
costs at most a constant times `1 + floor(log₂ s)` amortized. There is one uniform constant for
all legal histories: actual work for `m` operations with `n` insertions is at most that constant
times `m + n * floor(log₂ n)`, with binary logarithm zero at zero. Core histories are the
insert/extract-min/decrease-key theorem of Wayne, slide 3; extended histories also allow queries
and consume both disjoint inputs to every meld (slide 72). These bounds concern the handle
primitives, not the evaluation of a persistent forest. -/
public theorem rank_and_amortized_costs :
    ∃ C : Nat, ∀ {α : Type u} [LinearOrder α] {e : Bool} {h : Heap α} {m n w : Nat},
      History e h m n w →
      (∀ x ∈ h.live,
        (∀ (i : Nat) (hi : i < (h.children x).length),
          i ≤ h.rank (h.children x)[i] + 1) ∧
        (∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
          (∀ y ∈ t.elements, y ∈ h.live) ∧ Nat.fib (h.rank x + 2) ≤ t.elements.card) ∧
        Real.goldenRatio ^ h.rank x ≤ (Nat.fib (h.rank x + 2) : ℝ) ∧
        (h.rank x : ℝ) ≤ Real.logb Real.goldenRatio h.live.card) ∧
      (∀ {op : Op α} {h' : Heap α} {c : Nat}, Step h op h' c →
        c + 4 * h'.potential ≤ 4 * h.potential + C * op.allowance h.live.card) ∧
      (∀ {g : Heap α} {e' : Bool} {m' n' w' : Nat}, History e' g m' n' w' →
        Disjoint h.live g.live → 2 + 4 * (h.meld g).potential ≤
          4 * (h.potential + g.potential) + C) ∧
      w ≤ C * (m + n * n.log2) := by
  exact ⟨20, fun {α} _ {e h m n w} hist => by
    obtain ⟨v, q, count, budget⟩ := history_budget hist
    refine ⟨?_, step_allowance v, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, v.shape.subtree hx, golden_pow_le_fib _, ?_⟩
      · intro i hi
        have ordered := v.shape.order x hx i hi (by simp)
        have small := loss_le_one h (h.children x)[i]
        omega
      · have pos : 0 < (h.live.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
        apply (Real.le_logb_iff_rpow_le Real.one_lt_goldenRatio pos).mpr
        rw [Real.rpow_natCast]
        exact (golden_pow_le_fib _).trans (by exact_mod_cast v.shape.fib_bound hx)
    · intro g _ _ _ _ other sep
      rw [meld_credit v (history_budget other).1 sep]
      omega
    · have mul := Nat.mul_le_mul_right n.log2 (show q ≤ n by omega)
      omega⟩

end Cslib.Algorithms.Lean.MarkedFibonacci
