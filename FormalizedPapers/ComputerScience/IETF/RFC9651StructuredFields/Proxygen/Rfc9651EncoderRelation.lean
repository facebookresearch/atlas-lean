/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Encoder
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Utf8Relation
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Relation

/-!
# Relation: Proxygen `StructuredFieldsEncoder` is RFC 9651 serialization

`encodeList_eq`, `encodeDictionary_eq`, `appendItem_eq` (the body of `encodeItem`): for every
source object none of whose bare items is `NONE` and whose Parameters and Dictionaries have unique
keys (`SFList.UniqueKeys`, `Dict.UniqueKeys`, `Item.UniqueKeys`), the encoder succeeds exactly when
the Section 4.1.1-4.1.11 algorithms do, with the same octets; in particular both fail on the same
invalid values (an Integer out of range, a malformed key or Token). Every Proxygen source
object has unique keys: the entries of `Parameters` and `Dictionary` are private, and only `set`
adds a key, overwriting the value of an existing key instead (`StructuredFields.h:137-143,
160-161, 204-210, 231-232`); `setKey_keysUnique` is that invariant for the model of `set`.
`encodeDictionary_repeated_key` shows the encoder on a list with a repeated key. A `NONE` bare
item fails with `ENCODING_NULL_ITEM` (`appendBareItem_none`). The encoder writes the empty string
for an empty List or Dictionary; omitting the field (Section 4.1 step 1, `serializeListField`) is
the caller's job (`encodeList_field`).
-/

namespace StructuredFields.Proxygen.Rfc9651Enc

open StructuredFields.Spec (uint8_forall)

theorem toOption_bind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption >>= (fun a => (f a).toOption) := by cases x <;> rfl
theorem toOption_pure {ε α : Type} (a : α) : (pure a : Except ε α).toOption = some a := rfl
theorem toOption_map {ε α β : Type} (f : α → β) (x : Except ε α) :
    (Except.map f x).toOption = x.toOption.map f := by cases x <;> rfl
theorem opt_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl
theorem toOption_ite {ε α : Type} (c : Prop) [Decidable c] (x y : Except ε α) :
    (if c then x else y).toOption = if c then x.toOption else y.toOption := by split <;> rfl

theorem isValidKey_eq (k : Key) : (appendKey k).toOption = Spec.serKey k := by
  cases k with
  | nil => rfl
  | cons c r =>
    simp only [appendKey, isValidKey, Spec.serKey, Rfc9651.isLcAlpha_eq, Rfc9651.isKeyChar_fun]
    cases ((StructuredFields.isLcAlpha c || c == 0x2a) && (c :: r).all StructuredFields.isKeyChar) <;> rfl

theorem appendInteger_eq (v : Int) : (appendInteger v).toOption = Spec.serInteger v := by
  simp only [appendInteger, Spec.serInteger, toAppendInt, kMaxInteger, Spec.maxInteger]
  by_cases h1 : v < -999999999999999 <;> by_cases h2 : v > 999999999999999 <;>
    simp [h1, h2, Except.toOption]

/-- The trailing-zero trim of `appendDecimal` equals the specification's. -/
theorem frac_trim : ∀ f, f < 1000 → f ≠ 0 →
    (let digits : Bytes := [(f / 100).toUInt8 + 0x30, (f / 10 % 10).toUInt8 + 0x30, (f % 10).toUInt8 + 0x30]
     digits.take (if digits.getD 2 0 != 0x30 then 3 else if digits.getD 1 0 != 0x30 then 2 else 1)) =
    (([(f / 100).toUInt8 + 0x30, (f / 10 % 10).toUInt8 + 0x30, (f % 10).toUInt8 + 0x30] : Bytes).reverse.dropWhile
      (· == 0x30)).reverse := by
  decide +kernel

theorem appendDecimal_eq (t : Int) : (appendDecimal t).toOption = Spec.serDecimal t := by
  simp only [appendDecimal, Spec.serDecimal, kMaxDecimalMagnitude]
  split
  · rfl
  · by_cases hf : t.natAbs % 1000 = 0
    · have hc : (t.natAbs % 1000 == 0) = true := by rw [hf]; rfl
      rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · have hlt : t.natAbs % 1000 < 1000 := Nat.mod_lt _ (by decide)
      have := frac_trim (t.natAbs % 1000) hlt hf
      simp only [hf, beq_iff_eq, ↓reduceIte, Except.toOption]
      simp only at this
      rw [this]

theorem badStringChar_eq : ∀ c : UInt8, (c < 0x20 || c == 0x7f || c > 0x7f) = StructuredFields.isNonPrintable c :=
  uint8_forall (by decide +kernel)

theorem appendString_eq (s : Bytes) : (appendString s).toOption = Spec.serString s := by
  simp only [appendString, Spec.serString]
  have : (s.any fun c => c < 0x20 || c == 0x7f || c > 0x7f) = s.any StructuredFields.isNonPrintable := by
    congr 1; funext c; exact badStringChar_eq c
  rw [this]
  have hf : (fun (c : UInt8) => if c == 0x22 || c == 0x5c then [(0x5c : UInt8), c] else [c]) =
      (fun (c : UInt8) => if c == 0x5c || c == 0x22 then [(0x5c : UInt8), c] else [c]) := by
    funext c; rw [Bool.or_comm]
  rw [hf]
  cases s.any StructuredFields.isNonPrintable <;> rfl

theorem appendToken_eq (t : Bytes) : (appendToken t).toOption = Spec.serToken t := by
  cases t with
  | nil => rfl
  | cons c r =>
    simp only [appendToken, Spec.serToken, Rfc9651.isAlpha_eq, Rfc9651.isTokenChar_fun]
    cases h1 : StructuredFields.isAlpha c <;> cases h2 : (c == 0x2a) <;>
      cases List.all (c :: r) StructuredFields.isTokenChar <;> simp [bne, h2, Except.toOption]

theorem kLowerHex_eq : ∀ c : UInt8, kLowerHex (c >>> 4) = Spec.lowerHexDigit (c >>> 4) ∧
    kLowerHex (c &&& 0x0f) = Spec.lowerHexDigit (c &&& 0x0f) := uint8_forall (by decide +kernel)

theorem appendDisplayString_eq (u : Bytes) :
    (appendDisplayString u).toOption = Spec.serDisplayString u := by
  simp only [appendDisplayString, Spec.serDisplayString, Rfc9651.isValidUtf8_eq]
  have hf : (fun (c : UInt8) =>
      if c == 0x25 || c == 0x22 || c ≤ 0x1f || c ≥ 0x7f then
        [(0x25 : UInt8), kLowerHex (c >>> 4), kLowerHex (c &&& 0x0f)] else [c]) =
      (fun (c : UInt8) =>
      if c == 0x25 || c == 0x22 || c ≤ 0x1f || c ≥ 0x7f then
        [(0x25 : UInt8), Spec.lowerHexDigit (c >>> 4), Spec.lowerHexDigit (c &&& 0x0f)] else [c]) := by
    funext c; rw [(kLowerHex_eq c).1, (kLowerHex_eq c).2]
  rw [hf]
  cases utf8Valid u <;> rfl

theorem appendBareItem_eq (b : BareItem) :
    (appendBareItem (some b)).toOption = Spec.serBareItem .rfc9651 b := by
  cases b with
  | integer v => exact appendInteger_eq v
  | decimal t => exact appendDecimal_eq t
  | string s => exact appendString_eq s
  | token t => exact appendToken_eq t
  | byteSeq b => rfl
  | boolean b => cases b <;> rfl
  | date v =>
    simp only [appendBareItem, Spec.serBareItem, Spec.serInteger, toAppendInt, kMaxInteger,
      Spec.maxInteger, beq_self_eq_true, ↓reduceIte]
    by_cases h1 : v < -999999999999999 <;> by_cases h2 : v > 999999999999999 <;>
      simp [h1, h2, Except.toOption]
  | displayString u => exact appendDisplayString_eq u

theorem appendParameters_eq (ps : Params) (h : KeysUnique ps) :
    (appendParameters ps).toOption = Spec.serParams .rfc9651 ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    have ih := ih h.tail
    simp only [appendParameters, Spec.serParams, toOption_bind, isValidKey_eq, isTrueBoolean]
    by_cases hv : v = BareItem.boolean true
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, toOption_bind, toOption_pure, opt_pure, ih]
    · have hv' : (v == BareItem.boolean true) = false := decide_eq_false hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte, toOption_bind, toOption_pure, opt_pure, toOption_map,
        appendBareItem_eq, ih]

/-- `appendItem`, the body of `encodeItem`, is Section 4.1.3 on every Item whose Parameters have
unique keys. -/
theorem appendItem_eq (i : Item) (h : i.UniqueKeys) :
    (appendItem i).toOption = Spec.serItem .rfc9651 i := by
  simp only [appendItem, Spec.serItem, toOption_bind, toOption_pure, opt_pure, appendBareItem_eq,
    appendParameters_eq i.params h]

theorem appendItems_eq : ∀ (is : List Item), (∀ i ∈ is, i.UniqueKeys) →
    (appendItems is).toOption = Spec.serItems .rfc9651 is
  | [], _ => rfl
  | [i], h => appendItem_eq i (h i List.mem_cons_self)
  | i :: j :: rest, h => by
    simp only [appendItems, Spec.serItems, toOption_bind, toOption_pure, opt_pure,
      appendItem_eq i (h i List.mem_cons_self),
      appendItems_eq (j :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem appendListMember_eq (m : Member) (h : m.UniqueKeys) :
    (appendListMember m).toOption = Spec.serMember .rfc9651 m := by
  cases m with
  | item i => exact appendItem_eq i h
  | inner items ps =>
    simp only [appendListMember, appendInnerList, Spec.serMember, Spec.serInnerList, toOption_bind,
      toOption_pure, opt_pure, appendItems_eq items h.1, appendParameters_eq ps h.2]

/-- `encodeList` is Section 4.1.1 on every List whose Parameters have unique keys. -/
theorem encodeList_eq : ∀ (l : SFList), SFList.UniqueKeys l →
    (encodeList l).toOption = Spec.serList .rfc9651 l
  | [], _ => rfl
  | [m], h => appendListMember_eq m (h m List.mem_cons_self)
  | m :: n :: rest, h => by
    simp only [encodeList, Spec.serList, toOption_bind, toOption_pure, opt_pure,
      appendListMember_eq m (h m List.mem_cons_self),
      encodeList_eq (n :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem encodeDictMember_eq (k : Key) (m : Member) (h : m.UniqueKeys) :
    (encodeDictMember k m).toOption = Spec.serDictMember .rfc9651 k m := by
  cases m with
  | inner items ps =>
    simp only [encodeDictMember, Spec.serDictMember, toOption_bind, toOption_map, isValidKey_eq,
      appendListMember_eq (.inner items ps) h]
  | item i =>
    obtain ⟨b, ps⟩ := i
    by_cases hb : b = .boolean true
    · subst hb
      simp only [encodeDictMember, Spec.serDictMember, toOption_bind, toOption_map, isValidKey_eq,
        isTrueBoolean, beq_self_eq_true, ↓reduceIte, appendParameters_eq ps h]
    · have hb' : isTrueBoolean b = false := decide_eq_false hb
      simp only [encodeDictMember, toOption_bind, toOption_map, isValidKey_eq, hb',
        Bool.false_eq_true, ↓reduceIte, appendListMember_eq (.item ⟨b, ps⟩) h]
      unfold Spec.serDictMember
      cases b with
      | boolean bb =>
        cases bb
        · rfl
        · exact absurd rfl hb
      | _ => rfl

theorem appendBareItem_none : appendBareItem none = .error .encodingNullItem := rfl

/-- With the caller omitting the field for an empty List, the encoder realizes Section 4.1 on
every List whose Parameters have unique keys. -/
theorem encodeList_field (l : SFList) (h : SFList.UniqueKeys l) :
    (encodeList l).toOption.map (fun b => if l.isEmpty then Spec.FieldOut.omit else .value b) =
      Spec.serializeListField .rfc9651 l := by
  cases l with
  | nil => rfl
  | cons m rest =>
    simp only [Spec.serializeListField, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      encodeList_eq _ h]

/-- `encodeDictionary` is Section 4.1.2 on every Dictionary whose keys, and whose Parameters'
keys, are unique. -/
theorem encodeDictionary_eq : ∀ (d : Dict), Dict.UniqueKeys d →
    (encodeDictionary d).toOption = Spec.serDict .rfc9651 d
  | [], _ => rfl
  | [(k, m)], h => encodeDictMember_eq k m h.head
  | (k, m) :: p :: rest, h => by
    simp only [encodeDictionary, Spec.serDict, toOption_bind, toOption_pure, opt_pure,
      encodeDictMember_eq k m h.head, encodeDictionary_eq (p :: rest) h.tail]

/-- A list with a repeated key is not an RFC 9651 Dictionary (Section 3.2), and no Proxygen
`Dictionary` holds one: `set` overwrites the value of an existing key
(`StructuredFields.h:204-210`, `setKey`), and `entries_` is private (`:231-232`). The encoder does
not check for one (`StructuredFieldsEncoder.cpp:146-171` writes every entry), so on such a list it
emits both entries, as the transcription of Section 4.1.2 does; that output parses to one member.
Hence the `Dict.UniqueKeys` hypothesis of `encodeDictionary_eq`. -/
theorem encodeDictionary_repeated_key :
    let d : Dict := [(octets "a", .item ⟨.integer 1, []⟩), (octets "a", .item ⟨.integer 2, []⟩)]
    ¬ Dict.UniqueKeys d ∧ (encodeDictionary d).toOption = some (octets "a=1, a=2") ∧
      Spec.serDict .rfc9651 d = some (octets "a=1, a=2") ∧
      Spec.parseDict {} (octets "a=1, a=2") = some [(octets "a", .item ⟨.integer 2, []⟩)] := by
  decide +kernel

end StructuredFields.Proxygen.Rfc9651Enc
