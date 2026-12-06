/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Structured Field Values: data model and character classes

RFC 9651 Section 3 (data model) and the ABNF character classes of Appendix C, over octets.
Input and output are `List UInt8`. RFC 8941 uses the same model without Dates and Display Strings.

Representation choices (stated, not hidden):
* Integers, Dates: mathematical `Int`; the parsers bound them to 15 decimal digits.
* Decimals: an exact count of thousandths (`Int`). Every parsed Decimal has at most three
  fractional digits (Section 4.2.4 step 9.2), so this is exact for every parse result.
* Display Strings: the UTF-8 octets of the Unicode string (Section 4.2.10 decodes the octets
  as UTF-8 and fails if decoding fails; the octet form is a bijective encoding of the result).
* Ordered maps (Parameters, Dictionary): association lists, which can repeat a key, while
  Sections 3.1.2 and 3.2 require unique keys. `KeysUnique` states that for one list, and
  `Item.UniqueKeys`, `Member.UniqueKeys`, `SFList.UniqueKeys` and `Dict.UniqueKeys` for every
  Parameters and Dictionary in a value. They state only key uniqueness, not the rest of the data
  model's constraints (Integer ranges, key and Token syntax), which the serializers check by
  failing. The parsers produce unique keys (`parseList_uniqueKeys`, `parseDict_uniqueKeys`,
  `parseItemField_uniqueKeys`), and the theorems relating an encoder to Section 4.1 assume them.
-/

namespace StructuredFields

/-- Octet equality by `DecidableEq`. Core's default `BEq UInt8` comes from its order package and
pulls `Classical.choice` into every comparison; this instance keeps the axiom closure to
`propext` and `Quot.sound`. The instances are scoped to `StructuredFields`. -/
scoped instance (priority := high) instBEqUInt8Dec : BEq UInt8 := ⟨fun a b => decide (a = b)⟩

scoped instance (priority := high) instLawfulBEqUInt8Dec : LawfulBEq UInt8 where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

scoped instance (priority := high) instReflBEqUInt8Dec : ReflBEq UInt8 where
  rfl := decide_eq_true rfl

/-- Octet strings. -/
abbrev Bytes := List UInt8
/-- Dictionary and parameter keys. -/
abbrev Key := Bytes

/-- `s.toUTF8` as octets; used for readable examples. -/
def octets (s : String) : Bytes := s.toUTF8.data.toList

/-! ## Character classes (RFC 9651 Appendix C, RFC 5234 core rules, RFC 9110 `tchar`) -/

/-- `DIGIT` (RFC 5234). -/
def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39
/-- `lcalpha`, a lowercase letter. -/
def isLcAlpha (c : UInt8) : Bool := 0x61 ≤ c && c ≤ 0x7a
/-- An uppercase letter. -/
def isUcAlpha (c : UInt8) : Bool := 0x41 ≤ c && c ≤ 0x5a
/-- `ALPHA` (RFC 5234). -/
def isAlpha (c : UInt8) : Bool := isLcAlpha c || isUcAlpha c

/-- RFC 9110 Section 5.6.2 `tchar`. -/
def isTchar (c : UInt8) : Bool :=
  isAlpha c || isDigit c || c == 0x21 || c == 0x23 || c == 0x24 || c == 0x25 || c == 0x26 ||
  c == 0x27 || c == 0x2a || c == 0x2b || c == 0x2d || c == 0x2e || c == 0x5e || c == 0x5f ||
  c == 0x60 || c == 0x7c || c == 0x7e

/-- Characters a Token may contain after its first: `tchar / ":" / "/"` (Section 4.2.6). -/
def isTokenChar (c : UInt8) : Bool := isTchar c || c == 0x3a || c == 0x2f

/-- `lcalpha / DIGIT / "_" / "-" / "." / "*"` (Section 4.2.3.3). -/
def isKeyChar (c : UInt8) : Bool :=
  isLcAlpha c || isDigit c || c == 0x5f || c == 0x2d || c == 0x2e || c == 0x2a

/-- `ALPHA / DIGIT / "+" / "/" / "="` (Section 4.2.7 step 6). -/
def isBase64Char (c : UInt8) : Bool := isAlpha c || isDigit c || c == 0x2b || c == 0x2f || c == 0x3d

/-- `%x30-39 / %x61-66` (Section 4.2.10 step 4.3.2). -/
def isLowerHex (c : UInt8) : Bool := isDigit c || (0x61 ≤ c && c ≤ 0x66)

/-- `%x00-1f / %x7f-ff`: not VCHAR or SP (Sections 4.2.5 step 4.4, 4.2.10 step 4.2). -/
def isNonPrintable (c : UInt8) : Bool := c < 0x20 || 0x7f ≤ c

/-- The value of a lowercase hexadecimal digit. -/
def hexVal (c : UInt8) : UInt8 := if isDigit c then c - 0x30 else c - 0x61 + 10

/-- Decimal value of a string of ASCII digits. -/
def digitsVal (ds : Bytes) : Nat := ds.foldl (fun acc d => acc * 10 + (d.toNat - 0x30)) 0

/-- The longest prefix whose characters satisfy `p`, and the rest: the "while the first
character is ..., consume it" loops of Section 4.2. The recursive split is computed once per
octet. -/
def spanP (p : UInt8 → Bool) : Bytes → Bytes × Bytes
  | c :: r => if p c then let t := spanP p r; (c :: t.1, t.2) else ([], c :: r)
  | [] => ([], [])

/-! ## Data model (Section 3) -/

/-- Bare Items (Section 3.3): Integer, Decimal (in thousandths), String, Token, Byte Sequence,
Boolean, Date and Display String (its UTF-8 octets). -/
inductive BareItem where
  | integer (v : Int)
  | decimal (thousandths : Int)
  | string (s : Bytes)
  | token (t : Bytes)
  | byteSeq (b : Bytes)
  | boolean (b : Bool)
  | date (v : Int)
  | displayString (utf8 : Bytes)
  deriving DecidableEq, Repr

/-- Parameters (Section 3.1.2): an ordered map from keys to Bare Items. -/
abbrev Params := List (Key × BareItem)

/-- An Item (Section 3.3): a Bare Item with Parameters. -/
structure Item where
  /-- The Bare Item. -/
  bare : BareItem
  /-- Its Parameters. -/
  params : Params
  deriving DecidableEq, Repr

/-- A List or Dictionary member: an Item, or an Inner List with Parameters (Section 3.1.1). -/
inductive Member where
  | item (i : Item)
  | inner (items : List Item) (params : Params)
  deriving DecidableEq, Repr

/-- A List (Section 3.1). -/
abbrev SFList := List Member
/-- A Dictionary (Section 3.2): an ordered map from keys to members. -/
abbrev Dict := List (Key × Member)

/-- Ordered-map update used by Sections 4.2.2 step 2.4-2.5 and 4.2.3.2 step 2.7-2.8: overwrite
the value of an existing key in place (keeping its position), otherwise append. -/
def setKey {α : Type} (m : List (Key × α)) (k : Key) (v : α) : List (Key × α) :=
  if m.any (fun p => p.1 == k) then m.map (fun p => if p.1 == k then (k, v) else p)
  else m ++ [(k, v)]

/-- The value of a key in an ordered map, if present. -/
def lookupKey {α : Type} (m : List (Key × α)) (k : Key) : Option α :=
  (m.find? (fun p => p.1 == k)).map Prod.snd

/-! ## Unique keys in ordered maps (Sections 3.1.2, 3.2)

These predicates state only key uniqueness. A value can satisfy them and still be invalid in other
ways (an Integer out of range, an empty or uppercase key), which Section 4.1 rejects by failing
serialization. -/

/-- The keys of an association list are pairwise distinct. Section 3.1.2: "The keys are unique
within the scope of the Parameters they occur within"; Section 3.2: a Dictionary's members' "keys
are unique in the scope of the Dictionary they occur within". -/
def KeysUnique {α : Type} (m : List (Key × α)) : Prop := (m.map Prod.fst).Nodup

instance instDecidableKeysUnique {α : Type} (m : List (Key × α)) : Decidable (KeysUnique m) :=
  inferInstanceAs (Decidable (m.map Prod.fst).Nodup)

/-- The Parameters of an Item have unique keys (Section 3.1.2). -/
def Item.UniqueKeys (i : Item) : Prop := KeysUnique i.params

instance instDecidableItemUniqueKeys (i : Item) : Decidable i.UniqueKeys :=
  inferInstanceAs (Decidable (KeysUnique i.params))

/-- Every Parameters in a List or Dictionary member has unique keys: the Item's, or those of the
Inner List's Items and of the Inner List itself. -/
def Member.UniqueKeys : Member → Prop
  | .item i => i.UniqueKeys
  | .inner items ps => (∀ i ∈ items, i.UniqueKeys) ∧ KeysUnique ps

instance instDecidableMemberUniqueKeys : (m : Member) → Decidable m.UniqueKeys
  | .item i => inferInstanceAs (Decidable i.UniqueKeys)
  | .inner items ps => inferInstanceAs (Decidable ((∀ i ∈ items, i.UniqueKeys) ∧ KeysUnique ps))

/-- Every Parameters in a List has unique keys. -/
def SFList.UniqueKeys (l : SFList) : Prop := ∀ m ∈ l, m.UniqueKeys

instance instDecidableSFListUniqueKeys (l : SFList) : Decidable (SFList.UniqueKeys l) :=
  inferInstanceAs (Decidable (∀ m ∈ l, m.UniqueKeys))

/-- A Dictionary has unique keys (Section 3.2), and so does every Parameters in it. -/
def Dict.UniqueKeys (d : Dict) : Prop := KeysUnique d ∧ ∀ p ∈ d, p.2.UniqueKeys

instance instDecidableDictUniqueKeys (d : Dict) : Decidable (Dict.UniqueKeys d) :=
  inferInstanceAs (Decidable (KeysUnique d ∧ ∀ p ∈ d, p.2.UniqueKeys))

theorem KeysUnique.nil {α : Type} : KeysUnique ([] : List (Key × α)) := List.nodup_nil

theorem KeysUnique.tail {α : Type} {p : Key × α} {m : List (Key × α)} (h : KeysUnique (p :: m)) :
    KeysUnique m :=
  (List.nodup_cons.mp h).2

theorem Dict.UniqueKeys.head {k : Key} {m : Member} {d : Dict} (h : Dict.UniqueKeys ((k, m) :: d)) :
    m.UniqueKeys :=
  h.2 (k, m) List.mem_cons_self

theorem Dict.UniqueKeys.tail {p : Key × Member} {d : Dict} (h : Dict.UniqueKeys (p :: d)) : Dict.UniqueKeys d :=
  ⟨h.1.tail, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

/-- `setKey` (Sections 4.2.2 and 4.2.3.2; Proxygen's `Parameters::set` and `Dictionary::set`)
keeps the keys of an ordered map unique. -/
theorem setKey_keysUnique {α : Type} (m : List (Key × α)) (k : Key) (v : α) (h : KeysUnique m) :
    KeysUnique (setKey m k v) := by
  unfold setKey
  split
  · have hkeys : (m.map fun p => if p.1 == k then (k, v) else p).map Prod.fst = m.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp]
      split
      · next hk => exact (eq_of_beq hk).symm
      · rfl
    unfold KeysUnique
    rw [hkeys]
    exact h
  · next hany =>
    unfold KeysUnique
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hb' : b = k := by simpa using hb
    subst hb'
    exact hany (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hab⟩)

/-- Every entry of `setKey m k v` is an entry of `m` or carries `v`. -/
theorem mem_setKey {α : Type} {m : List (Key × α)} {k : Key} {v : α} {p : Key × α}
    (hp : p ∈ setKey m k v) : p ∈ m ∨ p.2 = v := by
  unfold setKey at hp
  split at hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split
    · exact Or.inr rfl
    · exact Or.inl hq
  · rcases List.mem_append.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (by simp at h; rw [h])

theorem Dict.UniqueKeys.setKey {d : Dict} {k : Key} {m : Member} (hd : Dict.UniqueKeys d) (hm : m.UniqueKeys) :
    Dict.UniqueKeys (setKey d k m) :=
  ⟨setKey_keysUnique d k m hd.1, fun p hp => (mem_setKey hp).elim (hd.2 p) (fun h => h ▸ hm)⟩

/-- RFC 8941 lacks Dates and Display Strings; RFC 9651 adds them. -/
inductive Profile where
  | rfc8941
  | rfc9651
  deriving DecidableEq, Repr

end StructuredFields
