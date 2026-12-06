/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/HeaderTable.cpp`, `proxygen/lib/http/codec/compress/HeaderTable.h` and `proxygen/lib/http/codec/compress/HPACKHeader.h` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Integer

/-!
# HPACK dynamic table (RFC 7541 §2.3, §4.1–§4.4)

`Spec` keeps the dynamic table as a newest-first list and evicts from its end, as §2.3.2 and
§4.3–§4.4 describe. `Model` transcribes `HeaderTable::add`, `evict`, `removeLast`, `reset`,
`setCapacity` and `isValid` with their `uint32_t` counters and `HPACKHeader::bytes()`. The ring
buffer (`table_`, `head_`, `length()`, `toInternal`/`toExternal`) and the names index are
abstracted as the same newest-first list.
-/

set_option autoImplicit false

namespace ProxygenH2

/-- A header field: name and value octets. -/
structure Header where
  /-- The name octets. -/
  name : List UInt8
  /-- The value octets. -/
  value : List UInt8
  deriving DecidableEq, Repr

/-- §4.1: an entry's size is its name length plus its value length plus 32. -/
def Header.size (h : Header) : Nat := h.name.length + h.value.length + 32

/-- §4.1: the size of the dynamic table is the sum of the sizes of its entries. -/
def tableSize (es : List Header) : Nat := (es.map Header.size).sum

/-- UTF-8 octets of a literal. -/
def octets (s : String) : List UInt8 := s.toUTF8.data.toList

private def hd (n v : String) : Header := ⟨octets n, octets v⟩

/-- Appendix A, the static table; StaticHeaderTable.cpp:24-84 lists the same 61 entries. -/
def staticTable : List Header := [
  hd ":authority" "", hd ":method" "GET", hd ":method" "POST",
  hd ":path" "/", hd ":path" "/index.html", hd ":scheme" "http",
  hd ":scheme" "https", hd ":status" "200", hd ":status" "204",
  hd ":status" "206", hd ":status" "304", hd ":status" "400",
  hd ":status" "404", hd ":status" "500", hd "accept-charset" "",
  hd "accept-encoding" "gzip, deflate", hd "accept-language" "", hd "accept-ranges" "",
  hd "accept" "", hd "access-control-allow-origin" "", hd "age" "",
  hd "allow" "", hd "authorization" "", hd "cache-control" "",
  hd "content-disposition" "", hd "content-encoding" "", hd "content-language" "",
  hd "content-length" "", hd "content-location" "", hd "content-range" "",
  hd "content-type" "", hd "cookie" "", hd "date" "",
  hd "etag" "", hd "expect" "", hd "expires" "",
  hd "from" "", hd "host" "", hd "if-match" "",
  hd "if-modified-since" "", hd "if-none-match" "", hd "if-range" "",
  hd "if-unmodified-since" "", hd "last-modified" "", hd "link" "",
  hd "location" "", hd "max-forwards" "", hd "proxy-authenticate" "",
  hd "proxy-authorization" "", hd "range" "", hd "referer" "",
  hd "refresh" "", hd "retry-after" "", hd "server" "",
  hd "set-cookie" "", hd "strict-transport-security" "", hd "transfer-encoding" "",
  hd "user-agent" "", hd "vary" "", hd "via" "",
  hd "www-authenticate" ""]

theorem staticTable_length : staticTable.length = 61 := by decide

namespace Spec

/-- §4.3–§4.4: evict entries from the end of the table until its size is at most `bound`. -/
def evictTo (bound : Nat) (es : List Header) : List Header :=
  if _h : tableSize es ≤ bound then es else evictTo bound es.dropLast
termination_by es.length
decreasing_by
  have : es ≠ [] := by rintro rfl; simp [tableSize] at _h
  simp only [List.length_dropLast]
  have := List.length_pos_iff.mpr this; omega

/-- §4.4: evict for room, then insert at the front; an entry larger than `cap` empties the table. -/
def insert (cap : Nat) (h : Header) (es : List Header) : List Header :=
  if h.size ≤ cap then h :: evictTo (cap - h.size) es else []

/-- §2.3.3: the entry at index `i` of the combined address space; `none` is a decoding error. -/
def lookup (dyn : List Header) (i : Nat) : Option Header :=
  if i = 0 then none
  else if i ≤ staticTable.length then staticTable[i - 1]?
  else dyn[i - staticTable.length - 1]?

end Spec

namespace Model

/-- `HPACKHeader::bytes()`: `kMinLength + realBytes()` in `uint32_t`, where `realBytes()`
saturates the length sum at `UINT32_MAX` (HPACKHeader.h:63-77). -/
def headerBytes (nameLen valueLen : Nat) : UInt32 :=
  32 + UInt32.ofNat (min (nameLen + valueLen) (2 ^ 32 - 1))

/-- `HPACKHeader::bytes()` of a header. -/
def bytes32 (h : Header) : UInt32 := headerBytes h.name.length h.value.length

/-- `HeaderTable` state: `entries` (newest first) stands for `table_` and `head_`. -/
structure Table where
  /-- The entries, newest first. -/
  entries : List Header
  /-- `bytes_`: the summed sizes of the entries. -/
  bytes : UInt32
  /-- `size_`: the entry count. -/
  size : UInt32
  /-- `capacity_`: the most `bytes_` may reach. -/
  capacity : UInt32
  deriving DecidableEq, Repr

/-- `removeLast()` (HeaderTable.cpp:118-140). -/
def removeLast (t : Table) : Table :=
  match t.entries.getLast? with
  | some e => { t with entries := t.entries.dropLast, bytes := t.bytes - bytes32 e, size := t.size - 1 }
  | none => { t with size := t.size - 1 }

/-- The `while (size_ > 0 && (bytes_ + needed > desiredCapacity))` loop of `evict`. -/
def evictLoop (needed desired : UInt32) (t : Table) : Table :=
  if _h : t.size > 0 ∧ t.bytes + needed > desired then evictLoop needed desired (removeLast t)
  else t
termination_by t.size.toNat
decreasing_by
  have h0 : 0 < t.size.toNat := UInt32.lt_iff_toNat_lt.mp _h.1
  have hs : (removeLast t).size = t.size - 1 := by unfold removeLast; split <;> rfl
  rw [hs, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- `evict(needed, desiredCapacity)` (HeaderTable.cpp:215-221) returns the number removed. -/
def evict (needed desired : UInt32) (t : Table) : Table × UInt32 :=
  (evictLoop needed desired t, t.size - (evictLoop needed desired t).size)

/-- `reset()` (HeaderTable.cpp:142-149); the capacity is unchanged. -/
def reset (t : Table) : Table := { t with entries := [], bytes := 0, size := 0 }

/-- `add(header)` (HeaderTable.cpp:33-65). -/
def add (h : Header) (t : Table) : Table × Bool :=
  if bytes32 h > t.capacity then (reset t, false)
  else
    let r := if t.bytes + bytes32 h > t.capacity then evict (bytes32 h) t.capacity t else (t, 1)
    if r.2 = 0 then (r.1, false)
    else ({ r.1 with entries := h :: r.1.entries, bytes := r.1.bytes + bytes32 h,
                     size := r.1.size + 1 }, true)

/-- `setCapacity(newCapacity)` (HeaderTable.cpp:151-172). -/
def setCapacity (c : UInt32) (t : Table) : Table × Bool :=
  if c = t.capacity then (t, true)
  else if c < t.capacity then
    if (evict 0 c t).1.bytes > c then ((evict 0 c t).1, false)
    else ({ (evict 0 c t).1 with capacity := c }, true)
  else ({ t with capacity := c }, true)

/-- `HeaderTable::isValid(index)` (HeaderTable.cpp:223-230). -/
def isValid (t : Table) (index : UInt32) : Bool := 0 < index && index ≤ t.size

/-- `HPACKDecoder::isValid(uint32_t)` (HPACKDecoder.cpp:125-131) with `isStatic`
(HPACKContext.cpp:97-99), the static table's `isValid` and `globalToDynamicIndex`. -/
def decoderIsValid (t : Table) (index : UInt32) : Bool :=
  if index ≤ 61 then 0 < index && index ≤ 61 else isValid t (index - 61)

/-- `HPACKContext::getHeader(uint32_t)` (HPACKContext.cpp:101-107). -/
def getHeader (t : Table) (index : UInt32) : Option Header :=
  if index ≤ 61 then staticTable[index.toNat - 1]? else t.entries[(index - 61).toNat - 1]?

end Model

/-- The table invariant: counters match the entries, the size fits, and no `uint32_t` sum wraps. -/
structure Inv (t : Model.Table) : Prop where
  bytes : t.bytes.toNat = tableSize t.entries
  size : t.size.toNat = t.entries.length
  fits : tableSize t.entries ≤ t.capacity.toNat
  cap : t.capacity.toNat < 2 ^ 31

/-- `HPACKHeader::bytes()` is the §4.1 size whenever that size fits in 32 bits. -/
theorem bytes32_toNat (h : Header) (hs : h.size < 2 ^ 32) : (Model.bytes32 h).toNat = h.size := by
  simp only [Header.size] at hs
  simp only [Model.bytes32, Model.headerBytes, Header.size, UInt32.toNat_add, UInt32.toNat_ofNat']
  rw [Nat.min_eq_left (by omega), Nat.mod_eq_of_lt (a := h.name.length + h.value.length) (by omega)]
  simp; omega

theorem tableSize_cons (h : Header) (es : List Header) :
    tableSize (h :: es) = h.size + tableSize es := by simp [tableSize]

private theorem tableSize_dropLast (es : List Header) (hne : es ≠ []) :
    tableSize es = tableSize es.dropLast + (es.getLast hne).size := by
  conv => lhs; rw [← List.dropLast_concat_getLast hne]
  simp [tableSize, List.map_append, List.sum_append]

theorem tableSize_prefix {p es : List Header} (hp : p <+: es) : tableSize p ≤ tableSize es := by
  obtain ⟨t, rfl⟩ := hp; simp [tableSize, List.map_append, List.sum_append]

private theorem evictTo_of_le {b : Nat} {es : List Header} (h : tableSize es ≤ b) :
    Spec.evictTo b es = es := by
  rw [Spec.evictTo]; exact dite_eq_left h

private theorem evictTo_of_gt {b : Nat} {es : List Header} (h : ¬ tableSize es ≤ b) :
    Spec.evictTo b es = Spec.evictTo b es.dropLast := by
  rw [Spec.evictTo]; exact dite_eq_right h

private theorem ne_nil_of_gt {b : Nat} {es : List Header} (h : ¬ tableSize es ≤ b) : es ≠ [] := by
  rintro rfl; simp [tableSize] at h

private theorem length_dropLast_lt {es : List Header} (hne : es ≠ []) :
    es.dropLast.length < es.length := by
  simp only [List.length_dropLast]; have := List.length_pos_iff.mpr hne; omega

theorem evictTo_prefix (b : Nat) (es : List Header) : Spec.evictTo b es <+: es := by
  by_cases h : tableSize es ≤ b
  · rw [evictTo_of_le h]; exact List.prefix_refl es
  · have := length_dropLast_lt (ne_nil_of_gt h)
    rw [evictTo_of_gt h]; exact (evictTo_prefix b es.dropLast).trans (List.dropLast_prefix es)
termination_by es.length

/-- After eviction the table fits within the bound (§4.3, §4.4). -/
theorem tableSize_evictTo (b : Nat) (es : List Header) : tableSize (Spec.evictTo b es) ≤ b := by
  by_cases h : tableSize es ≤ b
  · rw [evictTo_of_le h]; exact h
  · have := length_dropLast_lt (ne_nil_of_gt h)
    rw [evictTo_of_gt h]; exact tableSize_evictTo b es.dropLast
termination_by es.length

private theorem prefix_dropLast {p l : List Header} (hp : p <+: l) (hlt : p.length < l.length) :
    p <+: l.dropLast := by
  obtain ⟨t, rfl⟩ := hp
  have : t ≠ [] := by rintro rfl; simp at hlt
  rw [List.dropLast_append_of_ne_nil this]; exact List.prefix_append p _

/-- FIFO eviction keeps the longest newest-first prefix that fits the bound. -/
theorem evictTo_maximal (b : Nat) (es p : List Header) (hp : p <+: es) (hb : tableSize p ≤ b) :
    p.length ≤ (Spec.evictTo b es).length := by
  by_cases h : tableSize es ≤ b
  · rw [evictTo_of_le h]; exact hp.length_le
  · have := length_dropLast_lt (ne_nil_of_gt h)
    have hlt : p.length < es.length := by
      rcases Nat.lt_or_ge p.length es.length with h' | h'
      · exact h'
      · exact absurd (List.IsPrefix.eq_of_length_le hp h' ▸ hb) h
    rw [evictTo_of_gt h]; exact evictTo_maximal b es.dropLast p (prefix_dropLast hp hlt) hb
termination_by es.length

/-- Evicting to `m` after evicting to `n ≥ m` is evicting to `m`. -/
theorem evictTo_evictTo (m n : Nat) (hmn : m ≤ n) (es : List Header) :
    Spec.evictTo m (Spec.evictTo n es) = Spec.evictTo m es := by
  by_cases h : tableSize es ≤ n
  · rw [evictTo_of_le h]
  · have := length_dropLast_lt (ne_nil_of_gt h)
    have hm : ¬ tableSize es ≤ m := by omega
    rw [evictTo_of_gt h]; conv => rhs; rw [evictTo_of_gt hm]
    exact evictTo_evictTo m n hmn es.dropLast
termination_by es.length

/-- §4.4: after every insertion the table size is at most the maximum size. -/
theorem insert_size (cap : Nat) (h : Header) (es : List Header) :
    tableSize (Spec.insert cap h es) ≤ cap := by
  unfold Spec.insert
  split
  · rw [tableSize_cons]; have := tableSize_evictTo (cap - h.size) es; omega
  · simp [tableSize]

/-- §4.4: an entry larger than the maximum size empties the table. -/
theorem insert_oversized (cap : Nat) (h : Header) (es : List Header) (hc : cap < h.size) :
    Spec.insert cap h es = [] := by
  unfold Spec.insert; rw [ite_eq_right (by omega)]

/-- §2.3.2, §4.4: insertion keeps the newest entries in order and drops only the oldest. -/
theorem insert_prefix (cap : Nat) (h : Header) (es : List Header) :
    Spec.insert cap h es <+: h :: es := by
  unfold Spec.insert
  split
  · exact (List.prefix_cons_inj h).mpr (evictTo_prefix _ es)
  · exact List.nil_prefix

theorem length_le_tableSize (es : List Header) : 32 * es.length ≤ tableSize es := by
  induction es with
  | nil => simp [tableSize]
  | cons e es ih => rw [tableSize_cons]; simp only [Header.size, List.length_cons]; omega

private theorem removeLast_spec (t : Model.Table) (hb : t.bytes.toNat = tableSize t.entries)
    (hs : t.size.toNat = t.entries.length) (hne : t.entries ≠ []) :
    (Model.removeLast t).bytes.toNat = tableSize t.entries.dropLast ∧
    (Model.removeLast t).size.toNat = t.entries.dropLast.length ∧
    (Model.removeLast t).entries = t.entries.dropLast ∧ (Model.removeLast t).capacity = t.capacity := by
  have hts := tableSize_dropLast t.entries hne
  have hlen := List.length_pos_iff.mpr hne
  have hlt : (t.entries.getLast hne).size < 2 ^ 32 := by have := t.bytes.toNat_lt; omega
  have hbl := bytes32_toNat _ hlt
  unfold Model.removeLast; rw [List.getLast?_eq_some_getLast hne]
  refine ⟨?_, ?_, rfl, rfl⟩ <;> dsimp only
  · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hbl]; omega
  · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    simp [List.length_dropLast]; omega

private theorem evictLoop_spec (needed desired : UInt32) (t : Model.Table)
    (hb : t.bytes.toNat = tableSize t.entries) (hs : t.size.toNat = t.entries.length)
    (hnd : needed.toNat ≤ desired.toNat) (hw : tableSize t.entries + needed.toNat < 2 ^ 32) :
    (Model.evictLoop needed desired t).bytes.toNat = tableSize (Model.evictLoop needed desired t).entries ∧
    (Model.evictLoop needed desired t).size.toNat = (Model.evictLoop needed desired t).entries.length ∧
    (Model.evictLoop needed desired t).entries =
      Spec.evictTo (desired.toNat - needed.toNat) t.entries ∧
    (Model.evictLoop needed desired t).capacity = t.capacity := by
  have hsum : (t.bytes + needed).toNat = tableSize t.entries + needed.toNat := by
    rw [UInt32.toNat_add, hb]; exact Nat.mod_eq_of_lt hw
  rw [Model.evictLoop]
  by_cases hc : t.size > 0 ∧ t.bytes + needed > desired
  · rw [dite_eq_left hc]
    have hne : t.entries ≠ [] := by
      have := UInt32.lt_iff_toNat_lt.mp hc.1; simp at this
      exact List.length_pos_iff.mp (by omega)
    have hgt : ¬ tableSize t.entries ≤ desired.toNat - needed.toNat := by
      have := UInt32.lt_iff_toNat_lt.mp hc.2; omega
    obtain ⟨b', s', e', c'⟩ := removeLast_spec t hb hs hne
    have hpre := tableSize_prefix (List.dropLast_prefix t.entries)
    have := UInt32.lt_iff_toNat_lt.mp hc.1
    obtain ⟨i1, i2, i3, i4⟩ := evictLoop_spec needed desired (Model.removeLast t) (by rw [b', e'])
      (by rw [s', e']) hnd (by rw [e']; omega)
    rw [evictTo_of_gt hgt, ← e']; exact ⟨i1, i2, i3, i4.trans c'⟩
  · rw [dite_eq_right hc]
    refine ⟨hb, hs, ?_, rfl⟩
    rw [evictTo_of_le]
    rcases Decidable.not_and_iff_not_or_not.mp hc with h0 | h1
    · have : t.size.toNat = 0 := by simp [GT.gt, UInt32.lt_iff_toNat_lt] at h0; omega
      rw [hs, List.length_eq_zero_iff] at this; simp [this, tableSize]
    · simp only [GT.gt, UInt32.lt_iff_toNat_lt, hsum, Nat.not_lt] at h1; omega
termination_by t.size.toNat
decreasing_by
  have h0 := UInt32.lt_iff_toNat_lt.mp hc.1
  have : (Model.removeLast t).size = t.size - 1 := by unfold Model.removeLast; split <;> rfl
  rw [this, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp at h0 ⊢; omega))]
  simp at h0 ⊢; omega

/-- `add` refines §4.4 insertion, keeps the invariant and the capacity, and fails exactly for
oversized entries. -/
theorem add_spec (h : Header) (t : Model.Table) (ht : Inv t) (hs : h.size < 2 ^ 32) :
    (Model.add h t).1.entries = Spec.insert t.capacity.toNat h t.entries ∧
    Inv (Model.add h t).1 ∧ ((Model.add h t).2 = true ↔ h.size ≤ t.capacity.toNat) ∧
    (Model.add h t).1.capacity = t.capacity := by
  have hb := bytes32_toNat h hs
  have hl := length_le_tableSize t.entries
  have h32 : 32 ≤ h.size := by simp [Header.size]
  unfold Model.add
  by_cases hgt : Model.bytes32 h > t.capacity
  · have hlt : t.capacity.toNat < h.size := by have := UInt32.lt_iff_toNat_lt.mp hgt; omega
    rw [ite_eq_left hgt]
    exact ⟨(insert_oversized _ _ _ hlt).symm,
      ⟨by simp [Model.reset, tableSize], by simp [Model.reset], by simp [Model.reset, tableSize],
        ht.cap⟩, by simp; omega, rfl⟩
  · have hle : h.size ≤ t.capacity.toNat := by
      simp only [GT.gt, UInt32.lt_iff_toNat_lt, hb, Nat.not_lt] at hgt; exact hgt
    rw [ite_eq_right hgt]
    have hins : Spec.insert t.capacity.toNat h t.entries =
        h :: Spec.evictTo (t.capacity.toNat - h.size) t.entries := by
      unfold Spec.insert; rw [ite_eq_left hle]
    have hfit := tableSize_evictTo (t.capacity.toNat - h.size) t.entries
    have hpre := (evictTo_prefix (t.capacity.toNat - h.size) t.entries).length_le
    have hcap := ht.cap
    -- the state after the conditional `evict`
    have key : ∃ r : Model.Table × UInt32, (if t.bytes + Model.bytes32 h > t.capacity then
        Model.evict (Model.bytes32 h) t.capacity t else (t, 1)) = r ∧ r.2 ≠ 0 ∧
        r.1.bytes.toNat = tableSize r.1.entries ∧ r.1.size.toNat = r.1.entries.length ∧
        r.1.entries = Spec.evictTo (t.capacity.toNat - h.size) t.entries ∧
        r.1.capacity = t.capacity := by
      by_cases he : t.bytes + Model.bytes32 h > t.capacity
      · rw [ite_eq_left he]
        refine ⟨_, rfl, ?_⟩
        obtain ⟨e1, e2, e3, e4⟩ := evictLoop_spec (Model.bytes32 h) t.capacity t ht.bytes ht.size
          (by omega) (by have := ht.fits; omega)
        rw [hb] at e3
        refine ⟨?_, e1, e2, e3, e4⟩
        have hgt' : ¬ tableSize t.entries ≤ t.capacity.toNat - h.size := by
          have := UInt32.lt_iff_toNat_lt.mp he
          rw [UInt32.toNat_add, ht.bytes, hb, Nat.mod_eq_of_lt (by have := ht.fits; omega)] at this
          omega
        have hne := ne_nil_of_gt hgt'
        have hshort : (Model.evictLoop (Model.bytes32 h) t.capacity t).entries.length <
            t.entries.length := by
          rw [e3, evictTo_of_gt hgt']
          have := (evictTo_prefix (t.capacity.toNat - h.size) t.entries.dropLast).length_le
          have := length_dropLast_lt hne; omega
        have hts := ht.size
        simp only [Model.evict, ne_eq]
        intro h0
        have := congrArg UInt32.toNat h0
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))] at this
        simp at this; omega
      · rw [ite_eq_right he]
        refine ⟨_, rfl, by simp, ht.bytes, ht.size, ?_, rfl⟩
        rw [evictTo_of_le]
        simp only [GT.gt, UInt32.lt_iff_toNat_lt, Nat.not_lt] at he
        rw [UInt32.toNat_add, ht.bytes, hb, Nat.mod_eq_of_lt (by have := ht.fits; omega)] at he
        omega
    obtain ⟨r, hr, hr0, rb, rs, re, rc⟩ := key
    rw [hr, ite_eq_right hr0]
    have hrl := length_le_tableSize r.1.entries
    refine ⟨by rw [hins, re], ⟨?_, ?_, ?_, by rw [rc]; exact hcap⟩, by simp; exact hle, rc⟩
    · simp only [tableSize_cons, re] at rb ⊢
      rw [UInt32.toNat_add, rb, hb, ← re, Nat.mod_eq_of_lt (by rw [re]; omega)]; omega
    · simp only [List.length_cons]
      rw [UInt32.toNat_add, rs]; simp; rw [re] at hrl ⊢; omega
    · simp only [tableSize_cons, rc, re]; omega

/-- `setCapacity` refines §4.3 eviction and always succeeds under the invariant. -/
theorem setCapacity_spec (c : UInt32) (t : Model.Table) (ht : Inv t) (hc : c.toNat < 2 ^ 31) :
    (Model.setCapacity c t).2 = true ∧
    (Model.setCapacity c t).1.entries = Spec.evictTo c.toNat t.entries ∧
    (Model.setCapacity c t).1.capacity = c ∧ Inv (Model.setCapacity c t).1 := by
  have hf := ht.fits
  unfold Model.setCapacity
  by_cases heq : c = t.capacity
  · subst heq; rw [ite_eq_left rfl, evictTo_of_le hf]; exact ⟨rfl, rfl, rfl, ht⟩
  rw [ite_eq_right heq]
  by_cases hlt : c < t.capacity
  · rw [ite_eq_left hlt]
    obtain ⟨e1, e2, e3, e4⟩ := evictLoop_spec 0 c t ht.bytes ht.size (by simp) (by
      have := ht.cap; simp; omega)
    simp only [UInt32.toNat_zero, Nat.sub_zero] at e3
    have hfit := tableSize_evictTo c.toNat t.entries
    have hng : ¬ (Model.evict 0 c t).1.bytes > c := by
      simp only [Model.evict, GT.gt, UInt32.lt_iff_toNat_lt, e1, e3, Nat.not_lt]; exact hfit
    rw [ite_eq_right hng]
    exact ⟨rfl, e3, rfl, ⟨e1, e2, by simp only [Model.evict]; rw [e3]; exact hfit, hc⟩⟩
  · rw [ite_eq_right hlt]
    have hge : t.capacity.toNat ≤ c.toNat := by
      simp only [UInt32.lt_iff_toNat_lt, Nat.not_lt] at hlt; exact hlt
    rw [evictTo_of_le (by omega)]
    exact ⟨rfl, rfl, rfl, ⟨ht.bytes, ht.size, by simp; omega, hc⟩⟩

/-- Index validation with an in-range `uint32_t` index is exactly §2.3.3. -/
theorem decoderIsValid_iff (t : Model.Table) (ht : Inv t) (i : UInt32) :
    Model.decoderIsValid t i = true ↔ (Spec.lookup t.entries i.toNat).isSome := by
  have hs := ht.size
  unfold Model.decoderIsValid Model.isValid Spec.lookup
  rw [staticTable_length]
  by_cases h61 : i ≤ 61
  · have h61' : i.toNat ≤ 61 := UInt32.le_iff_toNat_le.mp h61
    rw [ite_eq_left h61]
    by_cases h0 : i.toNat = 0
    · rw [ite_eq_left h0]; simp [UInt32.lt_iff_toNat_lt, h0]
    · rw [ite_eq_right h0, ite_eq_left h61', Option.isSome_iff_ne_none, Ne, List.getElem?_eq_none_iff,
        staticTable_length]
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
        UInt32.toNat_zero]
      exact ⟨fun _ => by omega, fun _ => ⟨by omega, by simp; omega⟩⟩
  · have h61' : ¬ i.toNat ≤ 61 := fun h => h61 (UInt32.le_iff_toNat_le.mpr h)
    rw [ite_eq_right h61, ite_eq_right (by omega), ite_eq_right h61']
    have hsub : (i - 61).toNat = i.toNat - 61 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, hsub, hs, UInt32.toNat_zero]
    rw [Option.isSome_iff_ne_none, Ne, List.getElem?_eq_none_iff]
    exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- On a valid index, `getHeader` returns the §2.3.3 entry. -/
theorem getHeader_eq (t : Model.Table) (i : UInt32) (hv : Model.decoderIsValid t i = true) :
    Model.getHeader t i = Spec.lookup t.entries i.toNat := by
  unfold Model.decoderIsValid at hv
  unfold Model.getHeader Spec.lookup
  rw [staticTable_length]
  by_cases h61 : i ≤ 61
  · have h61' : i.toNat ≤ 61 := UInt32.le_iff_toNat_le.mp h61
    rw [ite_eq_left h61] at hv ⊢
    have h0 : i.toNat ≠ 0 := by simp [UInt32.lt_iff_toNat_lt] at hv; omega
    rw [ite_eq_right h0, ite_eq_left h61']
  · have h61' : ¬ i.toNat ≤ 61 := fun h => h61 (UInt32.le_iff_toNat_le.mpr h)
    rw [ite_eq_right h61, ite_eq_right (by omega), ite_eq_right h61']
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    simp

end ProxygenH2
