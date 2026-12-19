/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Get
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.Chain


/-!
# Preferred children and preferred paths

This module defines addresses, reference trees, access regions and preferred paths through
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.addressIndex`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.heapIndex`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.subtreeKeys`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.leftRegion`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.rightRegion`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.IsReferenceTree`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.mostRecent`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChild` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.IsPreferredPath`.

The depth estimates use
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.heapIndex_append`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.heapIndex_bounds` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.occupied_depth`.
The preferred-edge properties are proved in
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChild_edge`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChild_depth`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChild_parent_unique` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChild_parent_occupied`.
The comparison of maximal chains uses
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.terminal_chain_unique` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredPath_unique`.
The path bounds are proved in
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredPath_nodup` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredChain_length`.
The construction uses
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.exists_forward`,
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredPath_closed` and
`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.exists_preferredPath`.

## Main results

* `Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.preferredPaths_partition_and_length`:
  for a complete reference tree `P` on the keys `Fin n` (`IsReferenceTree P`), any access
  sequence `accesses` and any `time`, the maximal preferred paths for the first `time`
  accesses partition the keys, have no repeated nodes and have length at most
  `Nat.clog 2 (n + 1)`; and, when `n + 1 = 2 ^ height`, a node is occupied exactly when its
  depth is less than `height`, so the reference tree is perfect.

Source: Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004).
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths

/-- The path code of the node at a root-to-node address (`false` = left, `true` = right): the root
has code 1, and an address whose first step is left (right), followed by an address `a`, has code
`2c` (`2c + 1`), where `c` is the code of `a`. -/
def addressIndex : List Bool → PosNum
  | [] => .one
  | false :: address => .bit0 (addressIndex address)
  | true :: address => .bit1 (addressIndex address)

/-- The breadth-first index of the node at an address: the root is 1, and the left and right
children of the node with index `i` have indices `2i` and `2i + 1`. -/
def heapIndex (address : List Bool) : ℕ :=
  address.foldl (fun i right => 2 * i + if right then 1 else 0) 1

/-- Keys in the subtree rooted at an address, including its root. -/
def subtreeKeys {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  {key | ∃ suffix, P.get (addressIndex (address ++ suffix)) = some key}

/-- A node together with its left subtree. -/
def leftRegion {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  {key | P.get (addressIndex address) = some key} ∪ subtreeKeys P (address ++ [false])

/-- The right subtree, excluding the node itself. -/
def rightRegion {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  subtreeKeys P (address ++ [true])

/-- A complete BST on all keys: occupied breadth-first positions are exactly `1, …, n`,
each key occurs once, and left/right descendants are strictly smaller/larger than their root.
`Fin n` represents the source's `[n]` by `key ↦ key.val + 1`. Demaine, Harmon, Iacono and
Pătraşcu (FOCS 2004, Sec. 2) take the reference tree perfect, with `n` one less than a power of
two. -/
def IsReferenceTree {n : ℕ} (P : BinaryTree (Fin n)) : Prop :=
  (∀ address, (P.get (addressIndex address)).isSome ↔ heapIndex address ≤ n) ∧
  (∀ key, ∃! address, P.get (addressIndex address) = some key) ∧
  (∀ address key, P.get (addressIndex address) = some key →
    (∀ x ∈ subtreeKeys P (address ++ [false]), x < key) ∧
    (∀ x ∈ rightRegion P address, key < x))

/-- The most recent access lying in the subtree of the node at an address, if any; accesses are
listed oldest first. -/
noncomputable def mostRecent {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address : List Bool) : Option (Fin n) := by
  classical
  exact history.reverse.find? (fun key => decide (key ∈ subtreeKeys P address))

/-- A leaf has no preferred child. At an internal node, the last access in its subtree
selects the left or right child according to its region; no such access selects no child. -/
noncomputable def preferredChild {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address : List Bool) : Option (List Bool) := by
  classical
  exact
    if (P.get (addressIndex (address ++ [false]))).isSome ∨
        (P.get (addressIndex (address ++ [true]))).isSome then
      match mostRecent P history address with
      | none => none
      | some key =>
        if key ∈ leftRegion P address then
          if (P.get (addressIndex (address ++ [false]))).isSome then
            some (address ++ [false]) else none
        else
          if (P.get (addressIndex (address ++ [true]))).isSome then
            some (address ++ [true]) else none
    else none

/-- A nonempty maximal path of occupied nodes following preferred children. Its first node
is not a preferred child, and its last node has no preferred child. -/
def IsPreferredPath {n : ℕ} (P : BinaryTree (Fin n)) (history : List (Fin n))
    (path : List (List Bool)) : Prop :=
  path ≠ [] ∧
  (∀ address ∈ path, (P.get (addressIndex address)).isSome) ∧
  path.IsChain (fun address next => preferredChild P history address = some next) ∧
  (∀ address, path.head? = some address →
    ∀ parent, preferredChild P history parent ≠ some address) ∧
  (∀ address, path.getLast? = some address → preferredChild P history address = none)

private theorem heapIndex_append (address : List Bool) (right : Bool) :
    heapIndex (address ++ [right]) = 2 * heapIndex address + if right then 1 else 0 := by
  simp [heapIndex, List.foldl_append]

private theorem heapIndex_bounds (address : List Bool) :
    2 ^ address.length ≤ heapIndex address ∧ heapIndex address < 2 ^ (address.length + 1) := by
  induction address using List.reverseRecOn with
  | nil => simp [heapIndex]
  | append_singleton address right ih =>
    rw [heapIndex_append]
    simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem occupied_depth {n : ℕ} (P : BinaryTree (Fin n)) (hP : IsReferenceTree P)
    (address : List Bool) (h : (P.get (addressIndex address)).isSome) :
    address.length < Nat.clog 2 (n + 1) := by
  apply (Nat.lt_clog_iff_pow_lt (by decide)).2
  have := (hP.1 address).1 h
  have := (heapIndex_bounds address).1
  omega

private theorem preferredChild_edge {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address next : List Bool)
    (h : preferredChild P history address = some next) :
    (∃ right, next = address ++ [right]) ∧ (P.get (addressIndex next)).isSome := by
  classical
  cases hm : mostRecent P history address with
  | none => simp [preferredChild, hm] at h
  | some key =>
    simp only [preferredChild, hm] at h
    split_ifs at h <;> simp_all

private theorem preferredChild_depth {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address next : List Bool)
    (h : preferredChild P history address = some next) : next.length = address.length + 1 := by
  obtain ⟨right, rfl⟩ := (preferredChild_edge P history address next h).1
  simp

private theorem preferredChild_parent_unique {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (a b next : List Bool)
    (ha : preferredChild P history a = some next)
    (hb : preferredChild P history b = some next) : a = b := by
  obtain ⟨ra, hea⟩ := (preferredChild_edge P history a next ha).1
  obtain ⟨rb, heb⟩ := (preferredChild_edge P history b next hb).1
  have hl : a.length = b.length := by
    have := preferredChild_depth P history a next ha
    have := preferredChild_depth P history b next hb
    omega
  exact List.append_inj_left (hea.symm.trans heb) hl

private theorem terminal_chain_unique (α : Type) (R : α → α → Prop)
    (hR : ∀ a b c, R a b → R a c → b = c)
    (p q : List α) (hp : p.IsChain R) (hq : q.IsChain R)
    (hhead : p.head? = q.head?)
    (hendp : ∀ a, p.getLast? = some a → ∀ b, ¬ R a b)
    (hendq : ∀ a, q.getLast? = some a → ∀ b, ¬ R a b) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp_all
    | cons a' q =>
      have haa' : a = a' := by simpa using hhead
      subst a'
      cases p with
      | nil =>
        cases q with
        | nil => rfl
        | cons b q => exact False.elim (hendp a rfl b (List.rel_of_isChain_cons_cons hq))
      | cons b p =>
        cases q with
        | nil => exact False.elim (hendq a rfl b (List.rel_of_isChain_cons_cons hp))
        | cons b' q =>
          have hbb' := hR a b b'
            (List.rel_of_isChain_cons_cons hp) (List.rel_of_isChain_cons_cons hq)
          subst b'
          congr 1
          exact ih (b :: q) hp.of_cons hq.of_cons rfl
            (fun x hx => hendp x (by simpa using hx))
            (fun x hx => hendq x (by simpa using hx))

private theorem preferredPath_unique {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (p q : List (List Bool))
    (hp : IsPreferredPath P history p) (hq : IsPreferredPath P history q)
    (address : List Bool) (hap : address ∈ p) (haq : address ∈ q) : p = q := by
  obtain ⟨pl, pr, rfl⟩ := List.mem_iff_append.mp hap
  obtain ⟨ql, qr, rfl⟩ := List.mem_iff_append.mp haq
  have cp := List.isChain_split.mp hp.2.2.1
  have cq := List.isChain_split.mp hq.2.2.1
  have hs : address :: pr = address :: qr := by
    apply terminal_chain_unique (List Bool) (fun a b => preferredChild P history a = some b)
      (fun a b c hb hc => Option.some.inj (hb.symm.trans hc)) _ _ cp.2 cq.2 rfl
    · intro a ha b hb
      have he := hp.2.2.2.2 a (by
        rw [List.getLast?_append_of_ne_nil pl (by simp)]
        exact ha)
      rw [he] at hb
      contradiction
    · intro a ha b hb
      have he := hq.2.2.2.2 a (by
        rw [List.getLast?_append_of_ne_nil ql (by simp)]
        exact ha)
      rw [he] at hb
      contradiction
  have ht : (pl ++ [address]).reverse = (ql ++ [address]).reverse := by
    apply terminal_chain_unique (List Bool) (fun a b => preferredChild P history b = some a)
      (fun a b c hb hc => preferredChild_parent_unique P history b c a hb hc) _ _
      (List.isChain_reverse.mpr cp.1) (List.isChain_reverse.mpr cq.1)
    · simp
    · intro a ha b hb
      rw [List.getLast?_reverse] at ha
      apply hp.2.2.2.1 a _ b hb
      cases pl <;> simpa using ha
    · intro a ha b hb
      rw [List.getLast?_reverse] at ha
      apply hq.2.2.2.1 a _ b hb
      cases ql <;> simpa using ha
  have ht' : pl = ql := by
    have he := congrArg List.reverse ht
    simpa using he
  rw [ht', hs]

private theorem preferredPath_nodup {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (path : List (List Bool))
    (hc : path.IsChain (fun a b => preferredChild P history a = some b)) : path.Nodup := by
  have hm : (path.map List.length).IsChain (· < ·) :=
    List.isChain_map_of_isChain List.length (fun a b hab => by
      have := preferredChild_depth P history a b hab
      omega) hc
  exact List.nodup_iff_pairwise_ne.mpr
    (hm.pairwise.of_map List.length (fun a b hab he => by subst b; exact Nat.lt_irrefl _ hab))

private theorem preferredChain_length {n : ℕ} (P : BinaryTree (Fin n))
    (hP : IsReferenceTree P) (history : List (Fin n)) (path : List (List Bool))
    (hc : path.IsChain (fun a b => preferredChild P history a = some b))
    (ho : ∀ a ∈ path, (P.get (addressIndex a)).isSome) :
    ∀ a, path.head? = some a → a.length + path.length ≤ Nat.clog 2 (n + 1) := by
  induction path with
  | nil => simp
  | cons a path ih =>
    intro x hx
    have hxa : x = a := by simpa using hx.symm
    subst x
    cases path with
    | nil =>
      have := occupied_depth P hP a (ho a (by simp))
      simp only [List.length_cons, List.length_nil]
      omega
    | cons b path =>
      have hs : preferredChild P history a = some b :=
        List.rel_of_isChain_cons_cons (R := fun x y => preferredChild P history x = some y) hc
      have hd := preferredChild_depth P history a b hs
      have hi := ih hc.of_cons (fun x hx => ho x (by simp [hx])) b rfl
      simp only [List.length_cons] at hi ⊢
      omega

private theorem exists_forward {n : ℕ} (P : BinaryTree (Fin n)) (hP : IsReferenceTree P)
    (history : List (Fin n)) (fuel : ℕ) (a : List Bool)
    (ho : (P.get (addressIndex a)).isSome)
    (hf : a.length + fuel = Nat.clog 2 (n + 1)) :
    ∃ path : List (List Bool), path.head? = some a ∧
      (∀ x ∈ path, (P.get (addressIndex x)).isSome) ∧
      path.IsChain (fun x y => preferredChild P history x = some y) ∧
      (∀ x, path.getLast? = some x → preferredChild P history x = none) := by
  induction fuel generalizing a with
  | zero =>
    have := occupied_depth P hP a ho
    omega
  | succ fuel ih =>
    cases hs : preferredChild P history a with
    | none => exact ⟨[a], rfl, by simpa, .singleton a, by simpa using hs⟩
    | some b =>
      have he := preferredChild_edge P history a b hs
      have hd := preferredChild_depth P history a b hs
      obtain ⟨path, hh, hop, hc, ht⟩ := ih b he.2 (by omega)
      cases path with
      | nil => simp at hh
      | cons c path =>
        have hcb : c = b := by simpa using hh
        subst c
        refine ⟨a :: b :: path, rfl, ?_, .cons_cons hs hc, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ho
          · exact hop x hx
        · intro x hx
          exact ht x (by simpa using hx)

private theorem preferredChild_parent_occupied {n : ℕ} (P : BinaryTree (Fin n))
    (hP : IsReferenceTree P) (history : List (Fin n)) (a b : List Bool)
    (h : preferredChild P history a = some b) : (P.get (addressIndex a)).isSome := by
  have he := preferredChild_edge P history a b h
  obtain ⟨right, rfl⟩ := he.1
  apply (hP.1 a).2
  have hb := (hP.1 (a ++ [right])).1 he.2
  rw [heapIndex_append] at hb
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega

private theorem preferredPath_closed {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (path : List (List Bool)) (hp : IsPreferredPath P history path)
    (a b : List Bool) (ha : a ∈ path) (hs : preferredChild P history a = some b) : b ∈ path := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp ha
  cases after with
  | nil =>
    have he := hp.2.2.2.2 a (by simp)
    rw [he] at hs
    contradiction
  | cons c after =>
    have hc : preferredChild P history a = some c :=
      (List.isChain_append_cons_cons.mp hp.2.2.1).2.1
    have hbc : b = c := Option.some.inj (hs.symm.trans hc)
    simp [hbc]

private theorem exists_preferredPath {n : ℕ} (P : BinaryTree (Fin n))
    (hP : IsReferenceTree P) (history : List (Fin n)) (a : List Bool)
    (ho : (P.get (addressIndex a)).isSome) :
    ∃ path, IsPreferredPath P history path ∧ a ∈ path := by
  classical
  induction a using (measure (fun a : List Bool => a.length)).wf.induction with
  | h a ih =>
    by_cases hs : ∃ parent, preferredChild P history parent = some a
    · obtain ⟨parent, hparent⟩ := hs
      have hd := preferredChild_depth P history parent a hparent
      obtain ⟨path, hp, hmem⟩ := ih parent (by change parent.length < a.length; omega)
        (preferredChild_parent_occupied P hP history parent a hparent)
      exact ⟨path, hp, preferredPath_closed P history path hp parent a hmem hparent⟩
    · have hd := occupied_depth P hP a ho
      obtain ⟨path, hh, hop, hc, ht⟩ := exists_forward P hP history
        (Nat.clog 2 (n + 1) - a.length) a ho (by omega)
      refine ⟨path, ⟨?_, hop, hc, ?_, ht⟩, ?_⟩
      · intro he
        subst path
        simp at hh
      · intro x hx parent hp
        have hxa : x = a := Option.some.inj (hx.symm.trans hh)
        subst x
        exact hs ⟨parent, hp⟩
      · cases path <;> simp_all

/-- **Preferred children and preferred paths.** Fix a complete reference BST `P` on `[n]`.
Here complete means levels are filled from left to right, as expressed by `IsReferenceTree`;
if `n + 1 = 2^height`, all occupied nodes have depth less than `height`, so the tree is perfect.
At time `time`, the history is the first `time` accesses, oldest first. The most recent access
within each internal node's subtree selects its left child for the node itself or a key in its
left subtree, and its right child for a key in its right subtree. Never-accessed subtrees and
leaves have no preferred child. Maximal preferred paths start at nodes that are not preferred
children and end at nodes without preferred children. They partition all keys, contain no
repeated nodes, and have at most `Nat.clog 2 (n + 1)` nodes, the ceiling of `log₂(n + 1)`.

Source: Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004). -/
public theorem preferredPaths_partition_and_length {n : ℕ} (P : BinaryTree (Fin n))
    (hP : IsReferenceTree P) (accesses : List (Fin n)) (time : ℕ) :
    (∀ key : Fin n, ∃! path : List (List Bool),
      IsPreferredPath P (accesses.take time) path ∧
        ∃ address ∈ path, P.get (addressIndex address) = some key) ∧
    (∀ path, IsPreferredPath P (accesses.take time) path →
      path.Nodup ∧ path.length ≤ Nat.clog 2 (n + 1)) ∧
    (∀ height : ℕ, n + 1 = 2 ^ height →
      ∀ address, (P.get (addressIndex address)).isSome ↔ address.length < height)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro key
    obtain ⟨a, ha, hua⟩ := hP.2.1 key
    have hoa : (P.get (addressIndex a)).isSome := by simp [ha]
    obtain ⟨path, hp, hmem⟩ := exists_preferredPath P hP (accesses.take time) a hoa
    refine ⟨path, ⟨hp, a, hmem, ha⟩, ?_⟩
    intro other hother
    obtain ⟨b, hb, hkey⟩ := hother.2
    have hba : b = a := hua b hkey
    subst b
    exact preferredPath_unique P (accesses.take time) other path hother.1 hp a hb hmem
  · intro path hp
    refine ⟨preferredPath_nodup P (accesses.take time) path hp.2.2.1, ?_⟩
    cases path with
    | nil => exact False.elim (hp.1 rfl)
    | cons a path =>
      have := preferredChain_length P hP (accesses.take time) (a :: path)
        hp.2.2.1 hp.2.1 a rfl
      omega
  · intro height hh address
    rw [hP.1 address]
    have hb := heapIndex_bounds address
    constructor
    · intro ho
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).1
      omega
    · intro hd
      have he := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (by omega : address.length + 1 ≤ height)
      omega

end Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths
