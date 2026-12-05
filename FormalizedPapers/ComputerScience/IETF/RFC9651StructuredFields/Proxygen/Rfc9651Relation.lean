/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Model
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Lemmas

/-!
# Relation: Proxygen `StructuredFieldsDecoder` refines RFC 9651 parsing

Main results:
* `decodeList_eq`, `decodeDictionary_eq`, `decodeItem_eq`: on every RFC 9110 field value
  (octets HTAB, SP, VCHAR, obs-text), decoding into a freshly constructed result object succeeds
  exactly when the Section 4.2 algorithm does, with the same value, where Section 4.2.7 step 7 is the decoder's
  `decodeContent` (folly's strict base64) and Section 4.2.10's UTF-8 check is `isValidUtf8`.

`Utf8Relation.isValidUtf8_eq` shows that the UTF-8 check is RFC 3629's. The base64 step stays the
decoder's own: `StructuredFieldsTest.proxygen_rejects_pad_bits` witnesses that it is stricter
than the recommended decoder (non-zero pad bits, a SHOULD NOT in Section 4.2.7).
-/

namespace StructuredFields.Proxygen.Rfc9651

open StructuredFields.Spec (Config uint8_forall spec_numberLoop_inv fraction_nonempty digit_ne_dot
  takeWhile_length_le spanP_colon spec_listLoop_rest spec_dictLoop_rest)

/-! ## Character helpers agree with the specification's -/

theorem isLcAlpha_eq : ∀ c, isLcAlpha c = StructuredFields.isLcAlpha c :=
  uint8_forall (by decide +kernel)
theorem isDigit_eq : ∀ c, isDigit c = StructuredFields.isDigit c :=
  uint8_forall (by decide +kernel)
theorem isAlpha_eq : ∀ c, isAlpha c = StructuredFields.isAlpha c :=
  uint8_forall (by decide +kernel)
theorem isKeyChar_eq : ∀ c, isKeyChar c = StructuredFields.isKeyChar c :=
  uint8_forall (by decide +kernel)
theorem isTokenChar_eq : ∀ c, (isTchar c || c == 0x3a || c == 0x2f) = StructuredFields.isTokenChar c :=
  uint8_forall (by decide +kernel)
theorem isBase64Char_eq : ∀ c, isBase64Char c = StructuredFields.isBase64Char c :=
  uint8_forall (by decide +kernel)
theorem isLowerHex_eq : ∀ c, isLowerHex c = StructuredFields.isLowerHex c :=
  uint8_forall (by decide +kernel)
theorem isInvalidAsciiChar_eq : ∀ c, isInvalidAsciiChar c = StructuredFields.isNonPrintable c :=
  uint8_forall (by decide +kernel)
theorem lowerHexValue_eq : ∀ c, lowerHexValue c = hexVal c := by
  intro c; rfl

theorem hexVal_lt : ∀ c, isLowerHex c = true → (hexVal c).toNat < 16 :=
  uint8_forall (by decide +kernel)

theorem shift_or_small : ∀ n, n < 16 → ∀ m, m < 16 →
    ((UInt8.ofNat n <<< 4) ||| UInt8.ofNat m) = UInt8.ofNat n * 16 + UInt8.ofNat m := by
  decide +kernel

theorem hexByte_eq (h l : UInt8) (hh : isLowerHex h = true) (hl : isLowerHex l = true) :
    ((lowerHexValue h <<< 4) ||| lowerHexValue l) = hexVal h * 16 + hexVal l := by
  rw [isLowerHex_eq] at hh hl
  have a := hexVal_lt h (by rw [isLowerHex_eq]; exact hh)
  have b := hexVal_lt l (by rw [isLowerHex_eq]; exact hl)
  have := shift_or_small _ a _ b
  simpa [lowerHexValue_eq, UInt8.ofNat_toNat] using this

/-! ## Cursor helpers -/

theorem removeSP_eq (s : Bytes) : removeSP s = Spec.dropSP s := by
  induction s with
  | nil => rfl
  | cons c r ih => simp [removeSP, Spec.dropSP, ih]

theorem removeOWS_eq (s : Bytes) : removeOWS s = Spec.dropOWS s := by
  induction s with
  | nil => rfl
  | cons c r ih => simp [removeOWS, Spec.dropOWS, ih]

theorem consume_eq (e : UInt8) (s : Bytes) : consume e s = Spec.consume e s := by
  cases s <;> rfl

theorem takeWhileP_eq (p : UInt8 → Bool) (s : Bytes) : takeWhileP p s = spanP p s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [takeWhileP, spanP]
    split <;> simp_all

theorem isKeyChar_fun : isKeyChar = StructuredFields.isKeyChar := funext isKeyChar_eq
theorem isTokenChar_fun : (fun d => isTchar d || d == 0x3a || d == 0x2f) = StructuredFields.isTokenChar :=
  funext isTokenChar_eq

/-! ## Leaf parsers -/

theorem parseKey_eq (s : Bytes) : (parseKey s).toOption = Spec.parseKey s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseKey, Spec.parseKey, isLcAlpha_eq, takeWhileP_eq, isKeyChar_fun]
    cases h1 : StructuredFields.isLcAlpha c <;> cases h2 : (c == 0x2a) <;> simp_all [Except.toOption]

theorem numberLoop_eq (s acc : Bytes) (dec : Bool) :
    (numberLoop s acc dec).toOption = Spec.numberLoop s acc dec := by
  induction s generalizing acc dec with
  | nil => rfl
  | cons c r ih =>
    simp only [numberLoop, Spec.numberLoop, isDigit_eq]
    cases dec <;>
      (split <;> (try split) <;> (try split) <;> simp_all [Except.toOption] <;>
        (try omega) <;>
        (try (have h : ¬ (16 < List.length acc + 1) := by omega
              simp only [h, ↓reduceIte]; exact (ih _).2)))

theorem parseUint64_some (ds : Bytes) (h1 : ds ≠ []) (h2 : ds.length ≤ 19) :
    parseUint64 ds = some (digitsVal ds) := by
  unfold parseUint64
  have : ds.isEmpty = false := by cases ds <;> simp_all
  simp [this]
  omega

theorem decimal_case (ip fp rest : Bytes) (sign : Int) (hip : ip ≠ []) (hipl : ip.length ≤ 19)
    (hfp : fp ≠ []) :
    (if fp.length > 3 then (Except.error .valueTooLong : Except DecodeError (BareItem × Bytes))
      else
        match parseUint64 ip, parseUint64 fp with
        | some i, some f => .ok (.decimal (sign * (i * 1000 + f * 10 ^ (3 - fp.length))), rest)
        | _, _ => .error .unparseableNumericType).toOption =
      (if fp.length > 3 then none
        else some (BareItem.decimal (sign * (digitsVal ip * 1000 + digitsVal fp * 10 ^ (3 - fp.length))))).map
        (·, rest) := by
  by_cases h3 : fp.length > 3
  · simp [h3, Except.toOption]
  · simp only [h3, ↓reduceIte]
    rw [parseUint64_some _ hip hipl, parseUint64_some _ hfp (by omega)]
    rfl

theorem parseNumber_eq (s : Bytes) : (parseNumber s).toOption = Spec.parseNumber s := by
  simp only [parseNumber, Spec.parseNumber]
  generalize hs : (if s.head? == some 0x2d then s.tail else s) = s'
  generalize hsign : (if s.head? == some 0x2d then (-1 : Int) else 1) = sign
  cases s' with
  | nil => rfl
  | cons c r =>
    simp only [isDigit_eq]
    by_cases hc : StructuredFields.isDigit c = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hl := numberLoop_eq (c :: r) [] false
      cases hn : numberLoop (c :: r) [] false with
      | error e =>
        rw [hn] at hl
        simp [Except.toOption] at hl
        simp [← hl, Except.toOption]
      | ok v =>
        obtain ⟨num, dec, rest⟩ := v
        rw [hn] at hl
        simp [Except.toOption] at hl
        rw [← hl]
        -- one step of the loop puts the first digit into `input_number`
        have hstep : Spec.numberLoop (c :: r) [] false = Spec.numberLoop r [c] false := by
          simp [Spec.numberLoop, hc]
        rw [hstep] at hl
        obtain ⟨t, ht, hdot, hlen⟩ := spec_numberLoop_inv r [c] false num rest dec hl.symm
        have hlen' : num.length ≤ 16 := hlen (by simp)
        have hne : num ≠ [] := by simp [ht]
        simp only [Spec.numberValue]
        cases dec with
        | false =>
          simp [parseUint64_some num hne (by omega), Except.toOption]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hlast : num.getLast? = some 0x2e
          · simp [hlast, Except.toOption]
          · have hlast' : (num.getLast? == some 0x2e) = false := by simp [hlast]
            simp only [hlast', Bool.false_eq_true, ↓reduceIte]
            have hmem : (0x2e : UInt8) ∈ num := by
              rcases hdot rfl with h | h
              · simp at h
              · rw [ht]; exact List.mem_append_right _ h
            have hfp := fraction_nonempty num hmem hlast
            have hc' : (c != 0x2e) = true := digit_ne_dot c hc
            have hip : num.takeWhile (· != 0x2e) ≠ [] := by
              rw [ht]; simp [hc']
            have hipl : (num.takeWhile (· != 0x2e)).length ≤ 19 :=
              Nat.le_trans (takeWhile_length_le _ _) (by omega)
            exact decimal_case _ _ rest sign hip hipl hfp
    · simp [hc, Except.toOption]

theorem stringLoop_eq : ∀ (s acc : Bytes), (stringLoop s acc).toOption = Spec.stringLoop s acc
  | [], _ => rfl
  | [c], acc => by
    simp only [stringLoop, Spec.stringLoop, isInvalidAsciiChar_eq]
    cases (c == 0x5c) <;> cases (c == 0x22) <;> cases StructuredFields.isNonPrintable c <;> rfl
  | c :: n :: r, acc => by
    simp only [stringLoop, Spec.stringLoop, isInvalidAsciiChar_eq]
    cases (c == 0x5c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (c == 0x22)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases StructuredFields.isNonPrintable c
        · simpa using stringLoop_eq (n :: r) (acc ++ [c])
        · rfl
      · rfl
    · simp only [↓reduceIte]
      have ih := stringLoop_eq r (acc ++ [n])
      cases h1 : (n == 0x22) <;> cases h2 : (n == 0x5c) <;> simp_all [Except.toOption, bne]

theorem parseString_eq (s : Bytes) : (parseString s).toOption = Spec.parseString s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseString, Spec.parseString]
    by_cases hc : c = 0x22
    · subst hc
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [← stringLoop_eq r []]
      cases stringLoop r [] <;> rfl
    · have h1 : (c != 0x22) = true := by simp [hc]
      have h2 : (c == 0x22) = false := by simp [hc]
      simp [h1, h2, Except.toOption]

theorem parseToken_eq (s : Bytes) : (parseToken s).toOption = Spec.parseToken s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseToken, Spec.parseToken, isAlpha_eq, takeWhileP_eq, isTokenChar_fun]
    cases h1 : StructuredFields.isAlpha c <;> cases h2 : (c == 0x2a) <;> simp_all [Except.toOption]

/-- The collection loop of `parseByteSequence` fails at the first non-base64 character before the
closing `:`, and otherwise returns the content and the rest from the closing `:` on. -/
theorem collectB64_eq (s acc : Bytes) :
    collectB64 s acc =
      if (spanP (· != 0x3a) s).1.all StructuredFields.isBase64Char then
        .ok (acc ++ (spanP (· != 0x3a) s).1, (spanP (· != 0x3a) s).2)
      else .error .invalidCharacter := by
  induction s generalizing acc with
  | nil => simp [collectB64, spanP]
  | cons c r ih =>
    simp only [collectB64, spanP, isBase64Char_eq]
    by_cases hc : c = 0x3a
    · subst hc; simp
    · have h1 : (c == 0x3a) = false := by simp [hc]
      have h2 : (c != 0x3a) = true := by simp [hc]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.all_cons]
      cases hb : StructuredFields.isBase64Char c
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [ih]
        simp

theorem parseByteSequence_eq (cfg : Config) (hb : cfg.b64 = decodeContent) (s : Bytes) :
    (parseByteSequence s).toOption = Spec.parseByteSeq cfg s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseByteSequence, Spec.parseByteSeq]
    by_cases hc : c = 0x3a
    · subst hc
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [collectB64_eq]
      have hcol := spanP_colon r
      generalize spanP (· != 0x3a) r = p at hcol ⊢
      obtain ⟨b, rr⟩ := p
      simp only at hcol ⊢
      rcases hcol with h | ⟨r', h⟩
      · subst h
        cases b.all StructuredFields.isBase64Char <;> rfl
      · subst h
        cases hall : b.all StructuredFields.isBase64Char
        · simp only [hall, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append,
            consume, beq_self_eq_true, hb]
          cases decodeContent b <;> rfl
    · have h1 : (c != 0x3a) = true := by simp [hc]
      simp [h1, Except.toOption]

theorem parseBoolean_eq (s : Bytes) : (parseBoolean s).toOption = Spec.parseBoolean s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseBoolean, Spec.parseBoolean]
    split
    · rfl
    · cases r with
      | nil => rfl
      | cons d r' =>
        simp only
        split
        · rfl
        · split <;> rfl

theorem parseDate_eq (s : Bytes) : (parseDate s).toOption = Spec.parseDate s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseDate, Spec.parseDate]
    split
    · rfl
    · rw [← parseNumber_eq]
      cases parseNumber r with
      | error e => rfl
      | ok v =>
        obtain ⟨b, r'⟩ := v
        cases b <;> rfl

theorem displayLoop_eq :
    ∀ (s acc : Bytes), (displayLoop s acc).toOption = Spec.displayLoop isValidUtf8 s acc
  | [], _ => rfl
  | [c], acc => by
    simp only [displayLoop, Spec.displayLoop, isInvalidAsciiChar_eq]
    cases StructuredFields.isNonPrintable c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (c == 0x25)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (c == 0x22)
        · rfl
        · simp only [↓reduceIte]; cases isValidUtf8 acc <;> rfl
      · rfl
    · rfl
  | [c, b], acc => by
    simp only [displayLoop, Spec.displayLoop, isInvalidAsciiChar_eq]
    repeat' split
    all_goals simp_all [Except.toOption]
  | c :: h :: l :: r, acc => by
    simp only [displayLoop, Spec.displayLoop, isInvalidAsciiChar_eq]
    cases StructuredFields.isNonPrintable c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (c == 0x25)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (c == 0x22)
        · simpa using displayLoop_eq (h :: l :: r) (acc ++ [c])
        · simp only [↓reduceIte]; cases isValidUtf8 acc <;> rfl
      · simp only [↓reduceIte, isLowerHex_eq]
        cases hh : StructuredFields.isLowerHex h <;> cases hl : StructuredFields.isLowerHex l
        · rfl
        · rfl
        · rfl
        · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
          rw [hexByte_eq h l (by rw [isLowerHex_eq]; exact hh) (by rw [isLowerHex_eq]; exact hl)]
          exact displayLoop_eq r _
    · rfl

theorem parseDisplayString_eq (s : Bytes) :
    (parseDisplayString s).toOption = Spec.parseDisplayString isValidUtf8 s := by
  match s with
  | [] => rfl
  | [c] =>
    simp only [parseDisplayString, consume, Spec.parseDisplayString]
    cases (c == 0x25) <;> rfl
  | c :: d :: rest =>
    simp only [parseDisplayString, consume, Spec.parseDisplayString]
    have := displayLoop_eq rest []
    cases h1 : (c == 0x25) <;> cases h2 : (d == 0x22) <;> simp only [h2, Bool.false_eq_true,
      ↓reduceIte, Bool.and_false, Bool.false_and, Bool.and_self] <;> try rfl
    rw [← this]
    cases displayLoop rest [] <;> rfl

theorem parseBareItem_eq (cfg : Config) (hp : cfg.profile = .rfc9651)
    (hb : cfg.b64 = decodeContent) (hu : cfg.utf8 = isValidUtf8) (s : Bytes) :
    (parseBareItem s).toOption = Spec.parseBareItem cfg s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [parseBareItem, Spec.parseBareItem, isDigit_eq, isAlpha_eq, hp, hu,
      beq_self_eq_true, Bool.true_and]
    split
    · exact parseNumber_eq _
    · split
      · exact parseString_eq _
      · split
        · exact parseToken_eq _
        · split
          · exact parseByteSequence_eq cfg hb _
          · split
            · exact parseBoolean_eq _
            · split
              · exact parseDate_eq _
              · split
                · exact parseDisplayString_eq _
                · rfl

/-! ## Structures -/

section Structures

variable (cfg : Config) (hp : cfg.profile = .rfc9651) (hb : cfg.b64 = decodeContent)
  (hu : cfg.utf8 = isValidUtf8)
include hp hb hu

theorem parametersLoop_eq :
    ∀ (n : Nat) (s : Bytes) (acc : Params),
      (parametersLoop n s acc).toOption = Spec.paramsLoop cfg n s acc
  | 0, _, _ => rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: rest, acc => by
    simp only [parametersLoop, Spec.paramsLoop]
    cases hc : (c != 0x3b)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [removeSP_eq]
      have hk := parseKey_eq (Spec.dropSP rest)
      cases hpk : parseKey (Spec.dropSP rest) with
      | error e => rw [hpk] at hk; simp only [Except.toOption] at hk; rw [← hk]; rfl
      | ok kr =>
        obtain ⟨k, r⟩ := kr
        rw [hpk] at hk
        simp only [Except.toOption] at hk
        rw [← hk]
        simp only [consume_eq]
        cases hcon : Spec.consume 0x3d r with
        | none => exact parametersLoop_eq n r _
        | some r' =>
          simp only
          have hv := parseBareItem_eq cfg hp hb hu r'
          cases hpv : parseBareItem r' with
          | error e => rw [hpv] at hv; simp only [Except.toOption] at hv; rw [← hv]; rfl
          | ok vr =>
            obtain ⟨v, r''⟩ := vr
            rw [hpv] at hv
            simp only [Except.toOption] at hv
            rw [← hv]
            exact parametersLoop_eq n r'' _
    · rfl

theorem parseParameters_eq (s : Bytes) : (parseParameters s).toOption = Spec.parseParams cfg s :=
  parametersLoop_eq cfg hp hb hu _ _ _

theorem parseItem_eq (s : Bytes) : (parseItem s).toOption = Spec.parseItem cfg s := by
  simp only [parseItem, Spec.parseItem]
  have hv := parseBareItem_eq cfg hp hb hu s
  cases hpv : parseBareItem s with
  | error e => rw [hpv] at hv; simp only [Except.toOption] at hv; rw [← hv]; rfl
  | ok br =>
    obtain ⟨b, r⟩ := br
    rw [hpv] at hv
    simp only [Except.toOption] at hv
    rw [← hv]
    simp only
    have hq := parseParameters_eq cfg hp hb hu r
    cases hpq : parseParameters r with
    | error e => rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl
    | ok pr => obtain ⟨p, r'⟩ := pr; rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl

theorem innerListLoop_eq :
    ∀ (n : Nat) (s : Bytes) (acc : List Item),
      (innerListLoop n s acc).toOption = Spec.innerLoop cfg n s acc
  | 0, _, _ => rfl
  | n + 1, s, acc => by
    simp only [innerListLoop, Spec.innerLoop, removeSP_eq, consume_eq]
    cases s.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hcl : Spec.consume 0x29 (Spec.dropSP s) with
      | some r =>
        simp only
        have hq := parseParameters_eq cfg hp hb hu r
        cases hpq : parseParameters r with
        | error e => rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl
        | ok pr => obtain ⟨p, r'⟩ := pr; rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl
      | none =>
        simp only
        have hi := parseItem_eq cfg hp hb hu (Spec.dropSP s)
        cases hpi : parseItem (Spec.dropSP s) with
        | error e => rw [hpi] at hi; simp only [Except.toOption] at hi; rw [← hi]; rfl
        | ok ir =>
          obtain ⟨it, r⟩ := ir
          rw [hpi] at hi
          simp only [Except.toOption] at hi
          rw [← hi]
          simp only
          cases r with
          | nil => rfl
          | cons c r' =>
            simp only
            cases h1 : (c == 0x20) <;> cases h2 : (c == 0x29) <;>
              simp only [bne, h1, h2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
                Bool.false_and, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true,
                ↓reduceIte] <;>
              first | rfl | exact innerListLoop_eq n _ _
    · rfl

theorem parseInnerList_eq (s : Bytes) : (parseInnerList s).toOption = Spec.parseInnerList cfg s := by
  simp only [parseInnerList, Spec.parseInnerList, consume_eq]
  cases Spec.consume 0x28 s with
  | none => rfl
  | some r => exact innerListLoop_eq cfg hp hb hu _ _ _

theorem parseItemOrInnerList_eq (s : Bytes) :
    (parseItemOrInnerList s).toOption = Spec.parseMember cfg s := by
  simp only [parseItemOrInnerList, Spec.parseMember]
  cases s.head? == some 0x28
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi := parseItem_eq cfg hp hb hu s
    cases hpi : parseItem s with
    | error e => rw [hpi] at hi; simp only [Except.toOption] at hi; rw [← hi]; rfl
    | ok ir => obtain ⟨i, r⟩ := ir; rw [hpi] at hi; simp only [Except.toOption] at hi; rw [← hi]; rfl
  · exact parseInnerList_eq cfg hp hb hu s

theorem listLoop_eq :
    ∀ (n : Nat) (s : Bytes) (acc : SFList),
      (listLoop n s acc).toOption = Spec.listLoop cfg n s acc
  | 0, _, _ => rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: s, acc => by
    simp only [listLoop, Spec.listLoop, removeOWS_eq]
    have hm := parseItemOrInnerList_eq cfg hp hb hu (c :: s)
    cases hpm : parseItemOrInnerList (c :: s) with
    | error e => rw [hpm] at hm; simp only [Except.toOption] at hm; rw [← hm]; rfl
    | ok mr =>
      obtain ⟨m, r⟩ := mr
      rw [hpm] at hm
      simp only [Except.toOption] at hm
      rw [← hm]
      simp only
      cases Spec.dropOWS r with
      | nil => rfl
      | cons d r' =>
        simp only
        cases d != 0x2c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (Spec.dropOWS r').isEmpty
          · exact listLoop_eq n _ _
          · rfl
        · rfl

theorem dictMember_eq (r : Bytes) : (dictMember r).toOption = Spec.dictMember cfg r := by
  simp only [dictMember, Spec.dictMember, consume_eq]
  cases Spec.consume 0x3d r with
  | some r' => exact parseItemOrInnerList_eq cfg hp hb hu r'
  | none =>
    simp only
    have hq := parseParameters_eq cfg hp hb hu r
    cases hpq : parseParameters r with
    | error e => rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl
    | ok pr => obtain ⟨p, r'⟩ := pr; rw [hpq] at hq; simp only [Except.toOption] at hq; rw [← hq]; rfl

theorem dictLoop_eq :
    ∀ (n : Nat) (s : Bytes) (acc : Dict),
      (dictLoop n s acc).toOption = Spec.dictLoop cfg n s acc
  | 0, _, _ => rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: s, acc => by
    simp only [dictLoop, Spec.dictLoop, removeOWS_eq]
    have hk := parseKey_eq (c :: s)
    cases hpk : parseKey (c :: s) with
    | error e => rw [hpk] at hk; simp only [Except.toOption] at hk; rw [← hk]; rfl
    | ok kr =>
      obtain ⟨k, r⟩ := kr
      rw [hpk] at hk
      simp only [Except.toOption] at hk
      rw [← hk]
      simp only
      have hm := dictMember_eq cfg hp hb hu r
      cases hpm : dictMember r with
      | error e => rw [hpm] at hm; simp only [Except.toOption] at hm; rw [← hm]; rfl
      | ok mr =>
        obtain ⟨m, r'⟩ := mr
        rw [hpm] at hm
        simp only [Except.toOption] at hm
        rw [← hm]
        simp only
        cases Spec.dropOWS r' with
        | nil => rfl
        | cons d r'' =>
          simp only
          cases d != 0x2c
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (Spec.dropOWS r'').isEmpty
            · exact dictLoop_eq n _ _
            · rfl
          · rfl

end Structures

/-! ## Top level -/

/-- RFC 9110 Section 5.5 field-value octets: HTAB, SP, VCHAR and obs-text. -/
def isFieldValue (s : Bytes) : Bool := s.all (fun c => c == 0x09 || (0x20 ≤ c && c != 0x7f))

theorem char_ok_of_field : ∀ c : UInt8, (c == 0x09 || (0x20 ≤ c && c != 0x7f)) = true →
    decide (c < 0x80) = true → isInvalidFieldValueChar c = false := uint8_forall (by decide +kernel)

theorem char_bad_of_high : ∀ c : UInt8, decide (c < 0x80) = false → isInvalidFieldValueChar c = true :=
  uint8_forall (by decide +kernel)

theorem asciiInput_of_field (s : Bytes) (hf : isFieldValue s = true) (ha : Spec.isAscii s = true) :
    isAsciiInput s = true := by
  simp only [isFieldValue, List.all_eq_true] at hf
  simp only [Spec.isAscii, List.all_eq_true] at ha
  simp only [isAsciiInput, Bool.not_eq_true', List.any_eq_false]
  intro c hc
  have := char_ok_of_field c (hf c hc) (ha c hc)
  simp [this]

theorem asciiInput_false_of_high (s : Bytes) (ha : Spec.isAscii s = false) : isAsciiInput s = false := by
  induction s with
  | nil => exact absurd ha (by decide)
  | cons c r ih =>
    unfold Spec.isAscii at ha
    simp only [List.all_cons] at ha
    unfold isAsciiInput
    rw [List.any_cons]
    cases hc : decide (c < 0x80)
    · rw [char_bad_of_high c hc, Bool.true_or]; rfl
    · rw [hc, Bool.true_and] at ha
      have hr := ih ha
      unfold isAsciiInput at hr
      cases hb : r.any isInvalidFieldValueChar
      · rw [hb] at hr; exact absurd hr (by decide)
      · rw [Bool.or_true]; rfl

section TopLevel

variable (cfg : Config) (hp : cfg.profile = .rfc9651) (hb : cfg.b64 = decodeContent)
  (hu : cfg.utf8 = isValidUtf8)
include hp hb hu

/-- On every field value, `decodeList` succeeds exactly when Section 4.2 does (list), with
the same List. -/
theorem decodeList_eq (s : Bytes) (hf : isFieldValue s = true) :
    (decodeList s).toOption = Spec.parseList cfg s := by
  simp only [decodeList, Spec.parseList]
  cases ha : Spec.isAscii s
  · rw [asciiInput_false_of_high s ha]; rfl
  · rw [asciiInput_of_field s hf ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, removeSP_eq]
    have hl := listLoop_eq cfg hp hb hu ((Spec.dropSP s).length + 1) (Spec.dropSP s) []
    cases hpl : listLoop ((Spec.dropSP s).length + 1) (Spec.dropSP s) [] with
    | error e => rw [hpl] at hl; simp only [Except.toOption] at hl; rw [← hl]; rfl
    | ok lr =>
      obtain ⟨l, r⟩ := lr
      rw [hpl] at hl
      simp only [Except.toOption] at hl
      rw [← hl]
      have := spec_listLoop_rest cfg _ _ _ l r hl.symm
      subst this
      rfl

theorem decodeDictionary_eq (s : Bytes) (hf : isFieldValue s = true) :
    (decodeDictionary s).toOption = Spec.parseDict cfg s := by
  simp only [decodeDictionary, Spec.parseDict]
  cases ha : Spec.isAscii s
  · rw [asciiInput_false_of_high s ha]; rfl
  · rw [asciiInput_of_field s hf ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, removeSP_eq]
    have hl := dictLoop_eq cfg hp hb hu ((Spec.dropSP s).length + 1) (Spec.dropSP s) []
    cases hpl : dictLoop ((Spec.dropSP s).length + 1) (Spec.dropSP s) [] with
    | error e => rw [hpl] at hl; simp only [Except.toOption] at hl; rw [← hl]; rfl
    | ok dr =>
      obtain ⟨d, r⟩ := dr
      rw [hpl] at hl
      simp only [Except.toOption] at hl
      rw [← hl]
      have := spec_dictLoop_rest cfg _ _ _ d r hl.symm
      subst this
      rfl

theorem decodeItem_eq (s : Bytes) (hf : isFieldValue s = true) :
    (decodeItem s).toOption = Spec.parseItemField cfg s := by
  simp only [decodeItem, Spec.parseItemField]
  cases ha : Spec.isAscii s
  · rw [asciiInput_false_of_high s ha]; rfl
  · rw [asciiInput_of_field s hf ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, removeSP_eq]
    have hi := parseItem_eq cfg hp hb hu (Spec.dropSP s)
    cases hpi : parseItem (Spec.dropSP s) with
    | error e => rw [hpi] at hi; simp only [Except.toOption] at hi; rw [← hi]; rfl
    | ok ir =>
      obtain ⟨i, r⟩ := ir
      rw [hpi] at hi
      simp only [Except.toOption] at hi
      rw [← hi]
      simp only [Spec.finish]
      cases (Spec.dropSP r).isEmpty <;> rfl

end TopLevel

/-- The configuration under which the decoder is exactly the Section 4.2 algorithm. -/
def proxygenConfig : Config := { profile := .rfc9651, b64 := decodeContent, utf8 := isValidUtf8 }

end StructuredFields.Proxygen.Rfc9651
