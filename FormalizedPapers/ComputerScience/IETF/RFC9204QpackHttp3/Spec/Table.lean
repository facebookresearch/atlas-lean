/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Table

/-!
# QPACK dynamic table (RFC 9204 §3.2, §2.2.3, §4.3, §4.5.2-4.5.6)

The decoder's dynamic table as a newest-first list with its insert count: insertion and
eviction (§3.2.2), capacity changes (§3.2.2, §4.3.1), and the resolution of absolute, relative
and post-Base indexes (§3.2.4-3.2.6) with the invalid references of §2.2.3.

RFC 9204 §3.2.1 sizes an entry as RFC 7541 §4.1 does (name length plus value length plus 32), and
§3.2.2 evicts from the end of the table as RFC 7541 §4.3-4.4 do. The header type, entry and table
sizes and FIFO eviction are therefore those of the RFC9113Http2Hpack development, exported here:
`ProxygenH2.Header`, `Header.size`, `tableSize`, `ProxygenH2.Spec.evictTo` and their lemmas. That
module also holds the Proxygen `HeaderTable` model, which this module does not use.
-/

set_option autoImplicit false

namespace ProxygenH3

export ProxygenH2 (Header Header.size tableSize tableSize_cons tableSize_prefix evictTo_prefix
  tableSize_evictTo evictTo_maximal evictTo_evictTo length_le_tableSize)

namespace Spec

export ProxygenH2.Spec (evictTo)

/-- The decoder's dynamic table (§3.2.1-3.2.3): entries newest first, the total number of
inserts, and the capacity. -/
structure QTable where
  /-- The entries, newest first. -/
  entries : List Header
  /-- The total number of inserts (the Insert Count). -/
  inserts : Nat
  /-- The capacity in octets. -/
  capacity : Nat
  deriving DecidableEq, Repr

/-- §3.2.2: evict until the entry fits, then insert; an entry larger than the capacity is a
connection error (`none`), where HPACK would empty the table. -/
def qinsert (t : QTable) (h : Header) : Option QTable :=
  if h.size ≤ t.capacity then
    some ⟨h :: evictTo (t.capacity - h.size) t.entries, t.inserts + 1, t.capacity⟩
  else none

/-- §3.2.2, §4.3.1: Set Dynamic Table Capacity; a value above the maximum is an error. -/
def qsetCapacity (maxCap c : Nat) (t : QTable) : Option QTable :=
  if c ≤ maxCap then some ⟨evictTo c t.entries, t.inserts, c⟩ else none

/-- §3.2.4: the entry with absolute index `a`, unless it was evicted or never inserted. -/
def entryAt (t : QTable) (a : Nat) : Option Header :=
  if a < t.inserts ∧ t.inserts - t.entries.length ≤ a then t.entries[t.inserts - 1 - a]? else none

/-- §3.2.5, §4.3.2, §4.3.4: encoder instructions count relative indexes back from the insert
count; §2.2.3: a reference to an evicted entry is an error. -/
def encoderRef (t : QTable) (r : Nat) : Option Header :=
  if r < t.inserts then entryAt t (t.inserts - 1 - r) else none

/-- §3.2.5-3.2.6, §4.5.2-4.5.6: a field line names absolute index `Base - 1 - i` (relative) or
`Base + i` (post-Base). §4.5.1.2 forbids a negative index; §2.2.3 makes an evicted entry, or one
at or above the Required Insert Count, an error. -/
def fieldRef (t : QTable) (ric base : Nat) (post : Bool) (i : Nat) : Option Header :=
  match (if post then some (base + i) else if i < base then some (base - 1 - i) else none) with
  | some a => if a < ric then entryAt t a else none
  | none => none

end Spec

theorem spec_fieldRef_some {s : Spec.QTable} {ric base : Nat} {post : Bool} {i : Nat} {h : Header}
    (hs : Spec.fieldRef s ric base post i = some h) :
    ∃ a, (if post then a = base + i else i < base ∧ a = base - 1 - i) ∧ a < ric ∧ a < s.inserts ∧
      s.inserts - s.entries.length ≤ a ∧ s.entries[s.inserts - 1 - a]? = some h := by
  unfold Spec.fieldRef at hs
  cases post
  · simp only [Bool.false_eq_true, ite_false] at hs ⊢
    by_cases hi : i < base
    · rw [ite_eq_left hi] at hs
      dsimp only at hs
      by_cases ha : base - 1 - i < ric
      · rw [ite_eq_left ha] at hs; unfold Spec.entryAt at hs
        by_cases hl : base - 1 - i < s.inserts ∧ s.inserts - s.entries.length ≤ base - 1 - i
        · rw [ite_eq_left hl] at hs; exact ⟨_, ⟨hi, rfl⟩, ha, hl.1, hl.2, hs⟩
        · rw [ite_eq_right hl] at hs; cases hs
      · rw [ite_eq_right ha] at hs; cases hs
    · rw [ite_eq_right hi] at hs; cases hs
  · simp only [ite_true] at hs ⊢
    by_cases ha : base + i < ric
    · rw [ite_eq_left ha] at hs; unfold Spec.entryAt at hs
      by_cases hl : base + i < s.inserts ∧ s.inserts - s.entries.length ≤ base + i
      · rw [ite_eq_left hl] at hs; exact ⟨_, rfl, ha, hl.1, hl.2, hs⟩
      · rw [ite_eq_right hl] at hs; cases hs
    · rw [ite_eq_right ha] at hs; cases hs

end ProxygenH3
