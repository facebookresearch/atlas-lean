/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Defs

/-!
# Stable hash tables

Array positions, stability between resizes, and load factor. For a canonical fixed-capacity
layout of finite clique key sets, stable insertion and deletion are possible exactly when
the compatibility graph admits a proper coloring by the physical slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StableHashTable

/-- An array of bindings in which each key occurs in at most one slot. -/
structure Table (U V : Type*) where
  /-- **Physical table slots.** Each array entry is either empty or holds one key and its value.

Source: Bender et al., [§1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for the
physical location of a stored element and its associated value. -/
  slots : Array (Option (U × V))
  /-- **Uniqueness of a key in the array.** Two bindings of one key have the same slot.

Source: Bender et al., [§1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for a stored
key's position. This is the dictionary invariant imposed by the table model. -/
  keys_unique : ∀ (i j : Fin slots.size) (key : U) (value₁ value₂ : V),
    slots[i.val] = some (key, value₁) → slots[j.val] = some (key, value₂) → i = j

/-- The specified key-value pair occupies the physical array index. -/
def At {U V : Type*} (table : Table U V) (key : U) (value : V)
    (index : Nat) : Prop :=
  ∃ slot : Fin table.slots.size, slot.val = index ∧
    table.slots[slot.val] = some (key, value)

/-- The number of distinct stored keys. -/
noncomputable def keyCount {U V : Type*} (table : Table U V) : Nat :=
  {key : U | ∃ (value : V) (index : Nat), At table key value index}.ncard

/-- Stored-key count divided by slot count, using rational division.
For an array with zero slots this is zero. -/
noncomputable def loadFactor {U V : Type*} (table : Table U V) : ℚ :=
  (keyCount table : ℚ) / (table.slots.size : ℚ)

/-- **Position-stable hash tables.** Define the predicate for a dynamic array hash table storing at
most `n` keys from `U` to be stable: every state respects the key bound, and across every
operation other than a resize, every key stored at an array index that is still stored after
the operation is stored at the same index, its associated value possibly changed. So a stored
key keeps its index until it is deleted or the table is resized.

States have arbitrary finite arrays, with key uniqueness as their only invariant. A transition
labelled `some key` is an operation on `key`, such as an insertion, a deletion or an update;
`none` marks a resize, including a resize that leaves the capacity unchanged. The requested
predicate is specified directly, without assuming stability of the transition relation.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul,
and Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once",
Journal of the ACM 70(6) (2023), arXiv:2109.04548, §1.1. -/
def stableHashTable {U V S : Type*} (n : Nat) (table : S → Table U V)
    (step : S → Option U → S → Prop) :
    {stable : Prop // stable ↔
      (∀ s : S, keyCount (table s) ≤ n) ∧
      ∀ (before after : S) (label : U), step before (some label) after →
        ∀ (key : U) (value : V) (index : Nat), At (table before) key value index →
          (∃ (value' : V) (index' : Nat), At (table after) key value' index') →
          ∃ value' : V, At (table after) key value' index} := by
  exact ⟨_, Iff.rfl⟩

/-- **A key has only one physical index.** Two bindings of the same key in the same table
must occupy the same array index, even if their values are not specified in advance.

Source: Bender et al., [*Iceberg Hashing*, §1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3),
for the position of a stored record. This uses key uniqueness in the table model. -/
theorem At.unique_index {U V : Type*} {t : Table U V} {x : U} {a b : V} {i j : ℕ}
    (p : At t x a i) (q : At t x b j) : i = j := by
  obtain ⟨u, rfl, hu⟩ := p
  obtain ⟨v, rfl, hv⟩ := q
  exact congrArg Fin.val (t.keys_unique u v x a b hu hv)


/-- **A continuously stored key keeps its index along an ordinary execution.** The initial
binding and any final binding for the same key have the same physical index if every step is
an ordinary operation and the key is present after each step. Values may change. The premise
excludes both a resize and deletion followed by reinsertion.

Source: Bender et al., [§1.1, referential stability](https://arxiv.org/pdf/2109.04548v3#page=3),
for retention of the position until deletion or resize. -/
theorem index_eq_of_surviving_trace {U V S : Type*} {n : ℕ} {t : S → Table U V}
    {step : S → Option U → S → Prop} (stable : (stableHashTable n t step).val)
    {key : U} {s u : S} (path : Relation.ReflTransGen
      (fun s u => (∃ label, step s (some label) u) ∧ ∃ v j, At (t u) key v j) s u)
    {v w : V} {i j : ℕ} (first : At (t s) key v i) (last : At (t u) key w j) : i = j := by
  have stay := ((stableHashTable n t step).property.mp stable).2
  suffices present : ∃ v', At (t u) key v' i by
    obtain ⟨v', atEnd⟩ := present
    exact atEnd.unique_index last
  clear last
  induction path with
  | refl => exact ⟨_, first⟩
  | tail _ edge ih =>
    obtain ⟨⟨label, ordinary⟩, present⟩ := edge
    obtain ⟨old, atOld⟩ := ih
    exact stay _ _ label ordinary key old i atOld present

private theorem same_slot {U V : Type*} {t : Table U V} {x y : U} {a b : V} {i : ℕ}
    (p : At t x a i) (q : At t y b i) : x = y := by
  obtain ⟨u, rfl, hu⟩ := p
  obtain ⟨v, eq, hv⟩ := q
  obtain rfl : v = u := Fin.ext eq
  exact congrArg Prod.fst (Option.some.inj (hu.symm.trans hv))

/-- **Canonical stable layouts for clique key sets.** The states are the finite cliques of
a compatibility graph, restricted to key sets of at most a prescribed size. Each key set has
one array of fixed capacity $m$ containing exactly those keys. Ordinary single-key edits
between admissible states must be position-stable. There are no resize transitions.

Sources:
- Bender et al., [*Iceberg Hashing*, §1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for position stability between resizes.
- G. Blelloch and D. Golovin, [*Strongly History-Independent Hashing with Applications*, §2, Definition 2.2](https://www.cs.cmu.edu/~dgolovin/papers/focs07.pdf#page=3), for canonical representation after the initial randomness is fixed. The clique states and simultaneous position-stability requirement are the model used here. -/
def HasStableCliqueLayout {U : Type*} [DecidableEq U] (G : SimpleGraph U) (limit m : ℕ) : Prop :=
  let S := {s : Finset U // G.IsClique (s : Set U) ∧ s.card ≤ limit}
  ∃ t : S → Table U Unit, (∀ s, (t s).slots.size = m) ∧
    (∀ s x, x ∈ s.val ↔ ∃ i, At (t s) x () i) ∧
    (stableHashTable limit t (fun (s : S) label (u : S) => ∃ x, label = some x ∧
      (u.val = insert x s.val ∨ s.val = insert x u.val))).val

private noncomputable def entry {U : Type*} {m : ℕ} (rank : U → Fin m) (s : Finset U)
    (i : Fin m) : Option (U × Unit) := by
  classical
  exact if h : ∃ x ∈ s, rank x = i then some (h.choose, ()) else none

private theorem entry_spec {U : Type*} {m : ℕ} (rank : U → Fin m) (s : Finset U)
    (inj : Set.InjOn rank (s : Set U)) (i : Fin m) (x : U) :
    entry rank s i = some (x, ()) ↔ x ∈ s ∧ rank x = i := by
  classical
  unfold entry
  split
  next h =>
    obtain ⟨mem, eq⟩ := h.choose_spec
    constructor
    · intro hx; obtain rfl := congrArg Prod.fst (Option.some.inj hx); exact ⟨mem, eq⟩
    · rintro ⟨hx, hr⟩; rw [inj mem hx (eq.trans hr.symm)]
  next h => exact ⟨by simp, fun p => (h ⟨x, p⟩).elim⟩

private noncomputable def fromColors {U : Type*} {m : ℕ} (rank : U → Fin m) (s : Finset U)
    (inj : Set.InjOn rank (s : Set U)) : Table U Unit where
  slots := Array.ofFn (entry rank s)
  keys_unique := by
    intro i j x a b hi hj
    cases a; cases b
    simp only [Array.getElem_ofFn] at hi hj
    exact Fin.ext (congrArg (Fin.val (n := m)) (((entry_spec _ _ inj _ _).mp hi).2.symm.trans
      ((entry_spec _ _ inj _ _).mp hj).2))

private theorem at_fromColors {U : Type*} {m : ℕ} (rank : U → Fin m) (s : Finset U)
    (inj : Set.InjOn rank (s : Set U)) (x : U) (i : ℕ) :
    At (fromColors rank s inj) x () i ↔ x ∈ s ∧ (rank x).val = i := by
  constructor
  · rintro ⟨j, rfl, hj⟩
    simp only [fromColors, Array.getElem_ofFn] at hj
    obtain ⟨mem, eq⟩ := (entry_spec _ _ inj _ _).mp hj
    exact ⟨mem, congrArg Fin.val eq⟩
  · rintro ⟨mem, rfl⟩
    refine ⟨⟨(rank x).val, by simp [fromColors]⟩, rfl, ?_⟩
    simp only [fromColors, Array.getElem_ofFn]
    exact (entry_spec _ _ inj _ _).mpr ⟨mem, rfl⟩

private theorem layout_of_slots {U : Type*} [DecidableEq U] (G : SimpleGraph U) (limit m : ℕ)
    (colors : U → Fin m) (injects : ∀ s : Finset U, G.IsClique (s : Set U) → s.card ≤ limit →
      Set.InjOn colors (s : Set U)) : HasStableCliqueLayout G limit m := by
  let S := {s : Finset U // G.IsClique (s : Set U) ∧ s.card ≤ limit}
  let edit (s : S) (label : Option U) (u : S) := ∃ x, label = some x ∧
    (u.val = insert x s.val ∨ s.val = insert x u.val)
  have inj (s : S) := injects s.val s.property.1 s.property.2
  let t (s : S) := fromColors colors s.val (inj s)
  refine ⟨t, fun _ => Array.size_ofFn, fun s x => ?_,
    (stableHashTable limit t edit).property.mpr ?_⟩
  · simp only [t, at_fromColors]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  · constructor
    · intro s
      have support : {x | ∃ (v : Unit) (i : ℕ), At (t s) x v i} = (s.val : Set U) := by
        ext x
        constructor
        · rintro ⟨⟨⟩, i, hi⟩; exact ((at_fromColors _ _ (inj s) _ i).mp hi).1
        · intro hx; exact ⟨(), _, (at_fromColors _ _ (inj s) _ _).mpr ⟨hx, rfl⟩⟩
      rw [keyCount, support, Set.ncard_coe_finset]
      exact s.property.2
    · rintro s u _ _ x v i before ⟨v', j, after⟩
      cases v; cases v'
      obtain ⟨mem, _⟩ := (at_fromColors _ _ (inj u) _ _).mp after
      exact ⟨(), (at_fromColors _ _ (inj u) _ _).mpr ⟨mem,
        ((at_fromColors _ _ (inj s) _ _).mp before).2⟩⟩

/-- **Stable canonical clique layouts are exactly proper slot colorings.** A fixed-capacity
array layout for clique key sets with any size limit of at least two is possible exactly when
the compatibility graph is $m$-colorable. Here the layout depends only on the set and is
stable under single-key edits. The key universe itself need not be finite.

Source: Bender et al., [§1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for the stability
requirement. The coloring equivalence under the additional canonical-layout and clique-state
hypotheses is derived here; it is not a lower bound for the paper's history-dependent table. -/
theorem stableCliqueLayout_iff_colorable {U : Type*} [DecidableEq U] (G : SimpleGraph U)
    (limit m : ℕ) (two : 2 ≤ limit) :
    HasStableCliqueLayout G limit m ↔ G.Colorable m := by
  classical
  let S := {s : Finset U // G.IsClique (s : Set U) ∧ s.card ≤ limit}
  let edit (s : S) (label : Option U) (u : S) := ∃ x, label = some x ∧
    (u.val = insert x s.val ∨ s.val = insert x u.val)
  constructor
  · rintro ⟨t, cap, rep, stable⟩
    let single (x : U) : S := ⟨{x}, by simp, by simp; omega⟩
    have present (x : U) : ∃ i, At (t (single x)) x () i := (rep _ _).mp (by simp [single])
    choose pos atPos using present
    let col (x : U) : Fin m := ⟨pos x, by
      obtain ⟨j, hj, _⟩ := atPos x; rw [← hj, ← cap (single x)]; exact j.isLt⟩
    have stay := ((stableHashTable limit t edit).property.mp stable).2
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y adj eq
    let pair : S := ⟨{x, y}, by simpa [adj.ne] using adj,
      by simpa [Finset.card_pair adj.ne] using two⟩
    have stepX : edit (single x) (some y) pair := ⟨y, rfl, Or.inl (Finset.pair_comm ..)⟩
    have stepY : edit (single y) (some x) pair := ⟨x, rfl, Or.inl rfl⟩
    have inPair (z) (hz : z ∈ pair.val) : ∃ (v : Unit) (i : ℕ), At (t pair) z v i :=
      let ⟨i, h⟩ := (rep _ _).mp hz; ⟨(), i, h⟩
    obtain ⟨a, ha⟩ := stay _ _ _ stepX _ _ _ (atPos x) (inPair x (by simp [pair]))
    obtain ⟨b, hb⟩ := stay _ _ _ stepY _ _ _ (atPos y) (inPair y (by simp [pair]))
    have same : pos x = pos y := congrArg Fin.val eq
    exact adj.ne (same_slot (same ▸ ha) hb)
  · rintro ⟨color⟩
    have inj (s : S) : Set.InjOn color (s.val : Set U) := by
      intro x hx y hy eq
      by_contra ne; exact color.valid (s.property.1 hx hy ne) eq
    exact layout_of_slots G limit m color (fun s hcl hlim => inj ⟨s, hcl, hlim⟩)

/-- **Canonical stability on unrestricted pairs needs a slot per key.** For a finite universe
in which any pair can coexist, a canonical stable layout exists precisely when there is a
physical slot for every possible key. This holds even if no state may contain more than two
keys. The conclusion does not apply to layouts that depend on insertion history.

Source: Bender et al., [§1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for referential
stability. This capacity obstruction is derived for canonical layouts with no resizes. -/
theorem completeGraph_layout_iff {U : Type*} [Fintype U] [DecidableEq U] (limit m : ℕ)
    (two : 2 ≤ limit) : HasStableCliqueLayout (⊤ : SimpleGraph U) limit m ↔ Fintype.card U ≤ m := by
  rw [stableCliqueLayout_iff_colorable _ _ _ two]
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, SimpleGraph.chromaticNumber_top]
  exact_mod_cast Iff.rfl

/-- **If only one key can be stored, one slot is always sufficient.** There is a canonical
stable one-slot layout for every key universe at occupancy limit one, irrespective of the
compatibility graph. Pair states are therefore essential to the coloring obstruction.

Source: Bender et al., [§1.1, p. 3](https://arxiv.org/pdf/2109.04548v3#page=3), for stability.
The one-key boundary of the canonical model is derived here. -/
theorem one_key_one_slot {U : Type*} [DecidableEq U] (G : SimpleGraph U) :
    HasStableCliqueLayout G 1 1 := by
  apply layout_of_slots G 1 1 (fun _ => 0)
  intro s _ lim x hx y hy _
  exact Finset.card_le_one.mp lim x hx y hy

end Cslib.Algorithms.Lean.StableHashTable
