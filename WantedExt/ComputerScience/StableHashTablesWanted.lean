/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation

/-!
# Stable hash tables

Array positions, stability between resizes, and load factor.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StableHashTable

/-- An array of bindings in which each key occurs in at most one slot. -/
structure Table (U V : Type*) where
  slots : Array (Option (U × V))
  keys_unique : ∀ (i j : Fin slots.size) (key : U) (value₁ value₂ : V),
    slots[i.val] = some (key, value₁) → slots[j.val] = some (key, value₂) → i = j

/-- The specified key-value pair occupies the physical array index. -/
def At {U V : Type*} (table : Table U V) (key : U) (value : V)
    (index : Nat) : Prop :=
  ∃ slot : Fin table.slots.size, slot.val = index ∧
    table.slots[slot.val] = some (key, value)

/-- The number of distinct stored keys, a finite set because the array is finite. -/
noncomputable def keyCount {U V : Type*} (table : Table U V) : Nat :=
  {key : U | ∃ (value : V) (index : Nat), At table key value index}.ncard

/-- Stored-key count divided by slot count, using rational division.
For an array with zero slots this is zero. -/
noncomputable def loadFactor {U V : Type*} (table : Table U V) : ℚ :=
  (keyCount table : ℚ) / (table.slots.size : ℚ)

/-- **Stable hash tables.** Define the predicate for a dynamic array hash table
storing at most `n` keys from `U` to be stable: every state respects the key bound,
and every stored key-value pair retains its array index throughout every finite
run of insertions and deletions of other keys between resizes. Thus an external
pointer represented by an array index continues to designate the same binding.
Deletion and reinsertion of the tracked key are excluded.

States have arbitrary finite arrays, with key uniqueness as their only invariant.
A transition labelled `some other` inserts or deletes `other`; `none` marks a
resize, including a resize that leaves the capacity unchanged. The requested
predicate is specified directly, without assuming stability of the transition
relation. Preservation includes the associated value, as in the cited source.
The load factor is given by `loadFactor`, with the zero-capacity convention above.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul,
and Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once",
Journal of the ACM 70(6) (2023), arXiv:2109.04548. -/
def_wanted stableHashTable {U V S : Type*} (n : Nat) (table : S → Table U V)
    (step : S → Option U → S → Prop) :
    {stable : Prop // stable ↔
      (∀ s : S, keyCount (table s) ≤ n) ∧
      ∀ (before after : S) (key : U) (value : V) (index : Nat),
        Relation.ReflTransGen
          (fun s t => ∃ other : U, key ≠ other ∧ step s (some other) t) before after →
        At (table before) key value index → At (table after) key value index}

end Cslib.Algorithms.Lean.StableHashTable
