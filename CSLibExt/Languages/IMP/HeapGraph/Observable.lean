/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph
public import Mathlib.Data.Finset.Filter

/-!
# The observable heap and observational equivalence

A running program can reach only the part of its heap that is reachable from the roots: cells
that no directed path of pointers reaches from a root cannot affect the rest of the computation.
This file describes that part of a heap graph `H`. It defines the reachable addresses of `H`, the
observable heap of `H`, which restricts `H` to its reachable cells, and observational equivalence,
under which two heaps have the same roots and the same pointers out of their reachable cells. Two
heaps are observationally equivalent exactly when their observable heaps are equal
(`obsEquiv_iff_observable_eq`).

Pointers, roots and reachability are restated for addresses (`PointsTo`, `IsRoot`,
`ReachableAddr`), so that heaps with different sets of allocated addresses can be compared.
`reachableAddr_iff_reflTransGen` characterizes reachability as the reflexive-transitive closure of
the pointer relation started from a root, and `ext_addr` decides equality of heaps from the
allocated addresses, the pointers and the roots. A heap without roots has no reachable cells, and
any two heaps without roots are observationally equivalent.

Cells carry no payload. The model has no allocator, collector, reclamation or concurrency.
Observational equivalence is equality of the observable parts of two heaps; it is not a contextual
equivalence of programs that run on them.

## References

* P. R. Wilson, *Uniprocessor garbage collection techniques*, in *Memory Management (IWMM 92)*,
  Lecture Notes in Computer Science 637, Springer, 1992, pp. 1–42; §1.2, "The Two-Phase
  Abstraction", of the extended version.
-/

@[expose] public section

namespace Cslib.IMP.HeapGraph

/-- **Pointers between addresses.** For a heap graph `H` and addresses `a` and `b`, `a` points to
`b` in `H` when both addresses are allocated in `H` and the cell at `a` has a pointer edge to the
cell at `b`. -/
def PointsTo {Addr : Type*} (H : HeapGraph Addr) (a b : Addr) : Prop :=
  ∃ (ha : a ∈ H.cells) (hb : b ∈ H.cells), H.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩

/-- **Root addresses.** An address `a` is a root of a heap graph `H` when `a` is allocated in `H`
and its cell is one of the roots of `H`. -/
def IsRoot {Addr : Type*} (H : HeapGraph Addr) (a : Addr) : Prop :=
  ∃ ha : a ∈ H.cells, (⟨a, ha⟩ : {x // x ∈ H.cells}) ∈ H.roots

/-- **Reachable addresses.** An address `a` is reachable in a heap graph `H` when `a` is allocated
in `H` and its cell is reachable from a root of `H` in the sense of `HeapGraph.Reachable`. -/
def ReachableAddr {Addr : Type*} (H : HeapGraph Addr) (a : Addr) : Prop :=
  ∃ ha : a ∈ H.cells, H.Reachable ⟨a, ha⟩

open scoped Classical in
/-- **Reachable cells.** The reachable cells of a heap graph `H` form the finite set of the
allocated addresses of `H` that are reachable from a root of `H`. -/
noncomputable def reachableCells {Addr : Type*} (H : HeapGraph Addr) : Finset Addr :=
  H.cells.filter H.ReachableAddr

open scoped Classical in
/-- **The observable heap.** The observable heap of a heap graph `H` is the restriction of `H` to
its reachable cells. Its allocated addresses are the reachable addresses of `H`, it has a pointer
edge between two of them exactly when `H` does, and its roots are the roots of `H`, all of which
are reachable. Cells that are not reachable, and the pointers stored in them, are left out. -/
noncomputable def observable {Addr : Type*} (H : HeapGraph Addr) : HeapGraph Addr where
  cells := H.reachableCells
  graph := ⟨fun u v => H.graph.Adj ⟨u.1, Finset.mem_of_mem_filter u.1 u.2⟩
    ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩⟩
  roots := {v | (⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩ : {x // x ∈ H.cells}) ∈ H.roots}

/-- **Observational equivalence of heap graphs.** Two heap graphs `H` and `H'` over the same type
of addresses are observationally equivalent when they have the same root addresses and, from every
address that is reachable in `H`, the same pointers. Neither the cells that are not reachable nor
the pointers stored in them are compared. This is equality of the parts of the two heaps that a
running program can reach, not a contextual equivalence of programs. -/
def ObsEquiv {Addr : Type*} (H H' : HeapGraph Addr) : Prop :=
  (∀ a, H.IsRoot a ↔ H'.IsRoot a) ∧ ∀ a b, H.ReachableAddr a → (H.PointsTo a b ↔ H'.PointsTo a b)

/-- **Reachability is the closure of the pointer relation from a root.** An address `a` is
reachable in a heap graph `H` if and only if some root address `r` of `H` reaches `a` by finitely
many `PointsTo` steps, including none. -/
theorem reachableAddr_iff_reflTransGen {Addr : Type*} {H : HeapGraph Addr} {a : Addr} :
    H.ReachableAddr a ↔ ∃ r, H.IsRoot r ∧ Relation.ReflTransGen H.PointsTo r a := by
  constructor
  · rintro ⟨_, hreach⟩
    obtain ⟨r, hr, hpath⟩ := HeapGraph.reachable_iff.mp hreach
    exact ⟨r.1, ⟨r.2, hr⟩,
      Relation.ReflTransGen.lift Subtype.val (fun u v h => ⟨u.2, v.2, h⟩) _ _ hpath⟩
  · rintro ⟨r, ⟨hr, hroot⟩, hpath⟩
    have key : ∀ b, Relation.ReflTransGen H.PointsTo r b →
        ∃ hb : b ∈ H.cells, Relation.ReflTransGen H.graph.Adj ⟨r, hr⟩ ⟨b, hb⟩ := by
      intro b hb
      induction hb with
      | refl => exact ⟨hr, .refl⟩
      | tail _ hbc ih =>
          obtain ⟨_, path⟩ := ih
          obtain ⟨_, hc, hadj⟩ := hbc
          exact ⟨hc, path.tail hadj⟩
    obtain ⟨ha, path⟩ := key a hpath
    exact ⟨ha, HeapGraph.reachable_iff.mpr ⟨⟨r, hr⟩, hroot, path⟩⟩

/-- **Reachable addresses are allocated.** Every address that is reachable in a heap graph `H` is
allocated in `H`. -/
theorem ReachableAddr.mem_cells {Addr : Type*} {H : HeapGraph Addr} {a : Addr}
    (h : H.ReachableAddr a) : a ∈ H.cells := by
  obtain ⟨ha, _⟩ := h
  exact ha

/-- **Roots are reachable.** Every root address of a heap graph `H` is reachable in `H`. -/
theorem IsRoot.reachableAddr {Addr : Type*} {H : HeapGraph Addr} {a : Addr} (h : H.IsRoot a) :
    H.ReachableAddr a := by
  obtain ⟨ha, hr⟩ := h
  exact ⟨ha, HeapGraph.reachable_iff.mpr ⟨⟨a, ha⟩, hr, .refl⟩⟩

/-- **Reachability is closed under pointers.** If an address `a` is reachable in a heap graph `H`
and `a` points to `b` in `H`, then `b` is reachable in `H`. -/
theorem ReachableAddr.pointsTo {Addr : Type*} {H : HeapGraph Addr} {a b : Addr}
    (ha : H.ReachableAddr a) (hab : H.PointsTo a b) : H.ReachableAddr b := by
  obtain ⟨_, hreach⟩ := ha
  obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp hreach
  obtain ⟨_, hb, hadj⟩ := hab
  exact ⟨hb, HeapGraph.reachable_iff.mpr ⟨r, hr, path.tail hadj⟩⟩

/-- **Membership in the reachable cells.** An address belongs to the reachable cells of a heap
graph `H` if and only if it is reachable in `H`. -/
theorem mem_reachableCells {Addr : Type*} {H : HeapGraph Addr} {a : Addr} :
    a ∈ H.reachableCells ↔ H.ReachableAddr a := by
  classical
  unfold reachableCells
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨ReachableAddr.mem_cells h, h⟩⟩

/-- **Heap graphs are determined by their addresses, pointers and roots.** Two heap graphs over
the same type of addresses are equal if they have the same allocated addresses, the same pointers
between addresses and the same root addresses. -/
theorem ext_addr {Addr : Type*} {H H' : HeapGraph Addr} (hcells : H.cells = H'.cells)
    (hpoints : ∀ a b, H.PointsTo a b ↔ H'.PointsTo a b)
    (hroots : ∀ a, H.IsRoot a ↔ H'.IsRoot a) : H = H' := by
  obtain ⟨c, g, r⟩ := H
  obtain ⟨c', g', r'⟩ := H'
  dsimp only at hcells
  subst hcells
  have hg : g = g' := by
    apply Digraph.ext
    funext u v
    apply propext
    constructor
    · intro huv
      obtain ⟨_, _, h'⟩ := (hpoints u.1 v.1).mp ⟨u.2, v.2, huv⟩
      exact h'
    · intro huv
      obtain ⟨_, _, h'⟩ := (hpoints u.1 v.1).mpr ⟨u.2, v.2, huv⟩
      exact h'
  have hr : r = r' := by
    ext v
    constructor
    · intro hv
      obtain ⟨_, h'⟩ := (hroots v.1).mp ⟨v.2, hv⟩
      exact h'
    · intro hv
      obtain ⟨_, h'⟩ := (hroots v.1).mpr ⟨v.2, hv⟩
      exact h'
  subst hg
  subst hr
  rfl

/-- Closed-set induction over the reachable addresses of a heap graph. -/
private theorem reachableAddr_induction {Addr : Type*} {H : HeapGraph Addr} {P : Addr → Prop}
    (hroot : ∀ r, H.IsRoot r → P r)
    (hstep : ∀ a b, H.ReachableAddr a → P a → H.PointsTo a b → P b)
    {a : Addr} (h : H.ReachableAddr a) : P a := by
  obtain ⟨r, hr, path⟩ := reachableAddr_iff_reflTransGen.mp h
  have key : ∀ b, Relation.ReflTransGen H.PointsTo r b → H.ReachableAddr b ∧ P b := by
    intro b hb
    induction hb with
    | refl => exact ⟨IsRoot.reachableAddr hr, hroot r hr⟩
    | tail _ hbc ih => exact ⟨ReachableAddr.pointsTo ih.1 hbc, hstep _ _ ih.1 ih.2 hbc⟩
  exact (key a path).2

/-- **The observable heap has the same reachable addresses.** An address is reachable in the
observable heap of a heap graph `H` if and only if it is reachable in `H`. -/
theorem reachableAddr_observable_iff {Addr : Type*} {H : HeapGraph Addr} {a : Addr} :
    H.observable.ReachableAddr a ↔ H.ReachableAddr a := by
  constructor
  · intro h
    exact mem_reachableCells.mp (ReachableAddr.mem_cells h)
  · refine reachableAddr_induction (P := H.observable.ReachableAddr) (fun r hr => ?_)
      (fun x y hx hPx hxy => ReachableAddr.pointsTo hPx ?_)
    · obtain ⟨hc, hroot⟩ := hr
      have hcell := mem_reachableCells.mpr (IsRoot.reachableAddr ⟨hc, hroot⟩)
      exact IsRoot.reachableAddr ⟨hcell, hroot⟩
    · obtain ⟨hxc, hyc, hadj⟩ := hxy
      exact ⟨mem_reachableCells.mpr hx,
        mem_reachableCells.mpr (ReachableAddr.pointsTo hx ⟨hxc, hyc, hadj⟩), hadj⟩

/-- **Pointers of the observable heap.** In the observable heap of a heap graph `H`, an address
`a` points to `b` if and only if `a` is reachable in `H` and `a` points to `b` in `H`. -/
theorem pointsTo_observable_iff {Addr : Type*} {H : HeapGraph Addr} {a b : Addr} :
    H.observable.PointsTo a b ↔ H.ReachableAddr a ∧ H.PointsTo a b := by
  constructor
  · rintro ⟨ha, hb, hadj⟩
    have ha' : H.ReachableAddr a := mem_reachableCells.mp ha
    have hb' : H.ReachableAddr b := mem_reachableCells.mp hb
    exact ⟨ha', ReachableAddr.mem_cells ha', ReachableAddr.mem_cells hb', hadj⟩
  · rintro ⟨ha, hab⟩
    obtain ⟨hac, hbc, hadj⟩ := hab
    have hb : H.ReachableAddr b := ReachableAddr.pointsTo ha ⟨hac, hbc, hadj⟩
    exact ⟨mem_reachableCells.mpr ha, mem_reachableCells.mpr hb, hadj⟩

/-- **The observable heap has the same roots.** An address is a root of the observable heap of a
heap graph `H` if and only if it is a root of `H`. -/
theorem isRoot_observable_iff {Addr : Type*} {H : HeapGraph Addr} {a : Addr} :
    H.observable.IsRoot a ↔ H.IsRoot a := by
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨ReachableAddr.mem_cells (mem_reachableCells.mp ha), hr⟩
  · rintro ⟨ha, hr⟩
    exact ⟨mem_reachableCells.mpr (IsRoot.reachableAddr ⟨ha, hr⟩), hr⟩

/-- **Taking the observable heap is idempotent.** The observable heap of the observable heap of a
heap graph `H` is the observable heap of `H`. -/
theorem observable_observable {Addr : Type*} (H : HeapGraph Addr) :
    H.observable.observable = H.observable := by
  apply ext_addr
  · ext a
    exact (mem_reachableCells (H := H.observable)).trans
      (reachableAddr_observable_iff.trans mem_reachableCells.symm)
  · intro a b
    refine (pointsTo_observable_iff (H := H.observable)).trans ⟨And.right, fun h => ?_⟩
    exact ⟨reachableAddr_observable_iff.mpr (pointsTo_observable_iff.mp h).1, h⟩
  · intro a
    exact isRoot_observable_iff (H := H.observable)

/-- **Observationally equivalent heaps have the same reachable addresses.** If heap graphs `H` and
`H'` are observationally equivalent, then an address is reachable in `H` if and only if it is
reachable in `H'`. -/
theorem ObsEquiv.reachableAddr_iff {Addr : Type*} {H H' : HeapGraph Addr} (h : H.ObsEquiv H')
    {a : Addr} : H.ReachableAddr a ↔ H'.ReachableAddr a := by
  constructor
  · exact reachableAddr_induction (P := H'.ReachableAddr)
      (fun r hr => IsRoot.reachableAddr ((h.1 r).mp hr))
      (fun x y hx hPx hxy => ReachableAddr.pointsTo hPx ((h.2 x y hx).mp hxy))
  · exact reachableAddr_induction (H := H') (P := H.ReachableAddr)
      (fun r hr => IsRoot.reachableAddr ((h.1 r).mpr hr))
      (fun x y _ hPx hxy => ReachableAddr.pointsTo hPx ((h.2 x y hPx).mpr hxy))

/-- **Observational equivalence is an equivalence relation.** Observational equivalence of heap
graphs over a type of addresses is reflexive, symmetric and transitive. -/
theorem obsEquiv_equivalence {Addr : Type*} : Equivalence (@ObsEquiv Addr) := by
  refine ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, fun h => ?_, fun h h' => ?_⟩
  · exact ⟨fun a => (h.1 a).symm,
      fun a b ha => (h.2 a b ((ObsEquiv.reachableAddr_iff h).mpr ha)).symm⟩
  · exact ⟨fun a => (h.1 a).trans (h'.1 a),
      fun a b ha => (h.2 a b ha).trans (h'.2 a b ((ObsEquiv.reachableAddr_iff h).mp ha))⟩

/-- **A heap is observationally equivalent to its observable heap.** Every heap graph `H` is
observationally equivalent to the observable heap of `H`. -/
theorem obsEquiv_observable {Addr : Type*} (H : HeapGraph Addr) : H.ObsEquiv H.observable := by
  refine ⟨fun _ => isRoot_observable_iff.symm, fun a b ha => ?_⟩
  exact ⟨fun hab => pointsTo_observable_iff.mpr ⟨ha, hab⟩,
    fun hab => (pointsTo_observable_iff.mp hab).2⟩

/-- **Observational equivalence is equality of observable heaps.** Two heap graphs `H` and `H'`
over the same type of addresses are observationally equivalent if and only if their observable
heaps are equal. -/
theorem obsEquiv_iff_observable_eq {Addr : Type*} {H H' : HeapGraph Addr} :
    H.ObsEquiv H' ↔ H.observable = H'.observable := by
  constructor
  · intro h
    apply ext_addr
    · ext a
      exact mem_reachableCells.trans
        ((ObsEquiv.reachableAddr_iff h).trans mem_reachableCells.symm)
    · intro a b
      rw [pointsTo_observable_iff, pointsTo_observable_iff]
      constructor
      · rintro ⟨ha, hab⟩
        exact ⟨(ObsEquiv.reachableAddr_iff h).mp ha, (h.2 a b ha).mp hab⟩
      · rintro ⟨ha', hab'⟩
        have ha := (ObsEquiv.reachableAddr_iff h).mpr ha'
        exact ⟨ha, (h.2 a b ha).mpr hab'⟩
    · intro a
      rw [isRoot_observable_iff, isRoot_observable_iff]
      exact h.1 a
  · intro h
    refine ⟨fun a => ?_, fun a b ha => ?_⟩
    · rw [← isRoot_observable_iff (H := H), h, isRoot_observable_iff]
    · have hobs : H.observable.ReachableAddr a := reachableAddr_observable_iff.mpr ha
      rw [h] at hobs
      have ha' : H'.ReachableAddr a := reachableAddr_observable_iff.mp hobs
      have key : H.observable.PointsTo a b ↔ H'.observable.PointsTo a b := by rw [h]
      rw [pointsTo_observable_iff, pointsTo_observable_iff] at key
      exact ⟨fun hab => (key.mp ⟨ha, hab⟩).2, fun hab => (key.mpr ⟨ha', hab⟩).2⟩

/-- **A heap without roots has no reachable cells.** If a heap graph `H` has no roots, then no
cell of `H` is reachable, even when `H` contains pointer cycles. -/
theorem not_reachable_of_roots_eq_empty {Addr : Type*} {H : HeapGraph Addr} (h : H.roots = ∅)
    (v : {a // a ∈ H.cells}) : ¬ H.Reachable v := by
  intro hv
  obtain ⟨r, hr, -⟩ := HeapGraph.reachable_iff.mp hv
  rw [h] at hr
  exact Set.notMem_empty r hr

/-- **A heap without roots has an empty observable heap.** If a heap graph `H` has no roots, then
the observable heap of `H` has no allocated addresses. -/
theorem observable_cells_eq_empty_of_roots_eq_empty {Addr : Type*} {H : HeapGraph Addr}
    (h : H.roots = ∅) : H.observable.cells = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨hc, hreach⟩ := mem_reachableCells.mp ha
  exact not_reachable_of_roots_eq_empty h ⟨a, hc⟩ hreach

/-- **Heaps without roots are observationally equivalent.** Any two heap graphs over the same type
of addresses that have no roots are observationally equivalent. -/
theorem obsEquiv_of_roots_eq_empty {Addr : Type*} {H H' : HeapGraph Addr} (h : H.roots = ∅)
    (h' : H'.roots = ∅) : H.ObsEquiv H' := by
  have none : ∀ (G : HeapGraph Addr), G.roots = ∅ → ∀ x, ¬ G.IsRoot x := by
    rintro G hG x ⟨_, hr⟩
    rw [hG] at hr
    exact Set.notMem_empty _ hr
  refine ⟨fun a => ⟨fun ha => absurd ha (none H h a), fun ha => absurd ha (none H' h' a)⟩,
    fun a b ha => ?_⟩
  obtain ⟨hc, hreach⟩ := ha
  exact absurd hreach (not_reachable_of_roots_eq_empty h ⟨a, hc⟩)

/-- **A heap is its own observable heap exactly when every cell is reachable.** The observable
heap of a heap graph `H` equals `H` if and only if every cell of `H` is reachable. -/
theorem observable_eq_self_iff {Addr : Type*} {H : HeapGraph Addr} :
    H.observable = H ↔ ∀ v : {a // a ∈ H.cells}, H.Reachable v := by
  constructor
  · intro h v
    have hv : v.1 ∈ H.observable.cells := by rw [h]; exact v.2
    obtain ⟨_, hreach⟩ := mem_reachableCells.mp hv
    exact hreach
  · intro hall
    have hreach : ∀ a, a ∈ H.cells → H.ReachableAddr a := fun a ha => ⟨ha, hall ⟨a, ha⟩⟩
    apply ext_addr
    · ext a
      exact mem_reachableCells.trans ⟨ReachableAddr.mem_cells, hreach a⟩
    · intro a b
      rw [pointsTo_observable_iff]
      exact ⟨And.right, fun hab => ⟨hreach a hab.1, hab⟩⟩
    · intro a
      exact isRoot_observable_iff

end Cslib.IMP.HeapGraph
