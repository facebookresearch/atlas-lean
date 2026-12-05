/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
RFC 7541 §5.2: Huffman-encoded string literals.

The encoded data is the bitwise concatenation of the Appendix B codes of the octets, padded
to an octet boundary with the most significant bits of the EOS code. A decoder must treat
as a decoding error padding strictly longer than 7 bits, padding that is not a prefix of
the EOS code, and a string containing the EOS symbol. `decode` is an executable reference
decoder; `decode_ok_iff` characterizes exactly the inputs it accepts and what it returns.
-/
import FormalizedPapers.ComputerScience.IETF.RFC7541Huffman.Bits

namespace Rfc7541.Huffman

/-- §5.2: the bitwise concatenation of the codes of the octets. -/
def concatCodes (s : List UInt8) : List Bool := s.flatMap fun b => codeBits b.toNat

/-- §5.2: the padding after `n` code bits, the most significant bits of the EOS code up to
the next octet boundary. -/
def padding (n : Nat) : List Bool := (codeBits eos).take ((8 - n % 8) % 8)

/-- §5.2 encoder. -/
def encode (s : List UInt8) : List UInt8 :=
  toOctets (concatCodes s ++ padding (concatCodes s).length)

/-- The three decoding errors §5.2 requires. -/
inductive DecodeError where
  /-- The string contains the EOS symbol. -/
  | eos
  /-- The padding is strictly longer than 7 bits. -/
  | paddingTooLong
  /-- The padding is not a prefix of the EOS code. -/
  | paddingNotEos
  deriving DecidableEq, Repr

/-- Decidable equality of results, scoped to `Rfc7541.Huffman`. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- The symbol whose code is exactly `p`, if any. -/
def symbolOf? (p : List Bool) : Option Nat := (List.range 257).find? fun s => codeBits s == p

/-- §5.2: the incomplete code `p` at the end of the data is padding. -/
def paddingResult (p : List Bool) : Except DecodeError (List UInt8) :=
  if 7 < p.length then .error .paddingTooLong
  else if p.isPrefixOf (codeBits eos) then .ok []
  else .error .paddingNotEos

/-- Decodes `bits`, where `p` holds the bits read since the last complete code. -/
def decodeFrom : List Bool → List Bool → Except DecodeError (List UInt8)
  | [], p => paddingResult p
  | b :: bs, p =>
    match symbolOf? (p ++ [b]) with
    | some s => if s = eos then .error .eos else (s.toUInt8 :: ·) <$> decodeFrom bs []
    | none => decodeFrom bs (p ++ [b])

/-- §5.2 reference decoder on bits. -/
def decodeBits (bits : List Bool) : Except DecodeError (List UInt8) := decodeFrom bits []

/-- §5.2 reference decoder on octets. -/
def decode (bs : List UInt8) : Except DecodeError (List UInt8) := decodeBits (toBits bs)

/-- No code is a prefix of `p`: `p` is an incomplete code. -/
def Incomplete (p : List Bool) : Prop := ∀ s, s < 257 → ¬ codeBits s <+: p

theorem concatCodes_nil : concatCodes [] = [] := rfl

theorem concatCodes_cons (b : UInt8) (s : List UInt8) :
    concatCodes (b :: s) = codeBits b.toNat ++ concatCodes s := List.flatMap_cons

theorem concatCodes_append (s t : List UInt8) :
    concatCodes (s ++ t) = concatCodes s ++ concatCodes t := List.flatMap_append

theorem symbolOf?_some {p : List Bool} {s : Nat} (h : symbolOf? p = some s) :
    s < 257 ∧ codeBits s = p := by
  refine ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), ?_⟩
  simpa using List.find?_some h

theorem symbolOf?_codeBits {s : Nat} (hs : s < 257) : symbolOf? (codeBits s) = some s := by
  cases h : symbolOf? (codeBits s) with
  | none =>
    exact absurd (List.find?_eq_none.mp h s (List.mem_range.mpr hs)) (by simp)
  | some t =>
    obtain ⟨ht, heq⟩ := symbolOf?_some h
    rw [codeBits_injective ht hs heq]

theorem symbolOf?_eq_none {p : List Bool} (h : ∀ s, s < 257 → codeBits s ≠ p) :
    symbolOf? p = none := by
  cases hp : symbolOf? p with
  | none => rfl
  | some s => exact absurd (symbolOf?_some hp).2 (h s (symbolOf?_some hp).1)

theorem incomplete_nil : Incomplete [] := by
  intro s hs h
  have hl := length_codeBits s
  rw [List.prefix_nil.mp h] at hl
  have := (lenOf_bounds s hs).1
  simp at hl
  omega

theorem incomplete_ones {k : Nat} (hk : k ≤ 7) : Incomplete (List.replicate k true) :=
  fun _ hs => not_codeBits_prefix_ones hk hs

/-- Bits that keep a string incomplete are absorbed into the pending code. -/
theorem decodeFrom_absorb (q r : List Bool) :
    ∀ p, Incomplete (p ++ q) → decodeFrom (q ++ r) p = decodeFrom r (p ++ q) := by
  induction q with
  | nil => intro p _; simp
  | cons b q ih =>
    intro p hp
    have hnone : symbolOf? (p ++ [b]) = none := by
      apply symbolOf?_eq_none
      intro s hs heq
      exact hp s hs (heq ▸ by simp [List.prefix_append_right_inj, List.cons_prefix_cons])
    have hp' : Incomplete ((p ++ [b]) ++ q) := by simpa using hp
    simp only [List.cons_append, decodeFrom, hnone]
    rw [ih (p ++ [b]) hp']
    simp

/-- A complete code is decoded to its symbol, or rejected if it is EOS. -/
theorem decodeFrom_code {s : Nat} (hs : s < 257) (r : List Bool) :
    decodeFrom (codeBits s ++ r) [] =
      if s = eos then .error .eos else (s.toUInt8 :: ·) <$> decodeFrom r [] := by
  have hlen := (lenOf_bounds s hs).1
  obtain ⟨init, last, hsplit⟩ : ∃ init last, codeBits s = init ++ [last] := by
    have hne : codeBits s ≠ [] := by
      intro h; have := length_codeBits s; rw [h] at this; simp at this; omega
    exact ⟨(codeBits s).dropLast, (codeBits s).getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hinit : Incomplete ([] ++ init) := by
    intro t ht hpre
    have hpre' : codeBits t <+: codeBits s := hsplit ▸ hpre.trans (List.prefix_append _ _)
    have := prefix_free ht hs hpre'
    subst this
    have h1 := hpre.length_le
    rw [hsplit] at h1
    simp at h1
    omega
  rw [hsplit, List.append_assoc, decodeFrom_absorb init ([last] ++ r) [] hinit]
  simp only [List.singleton_append, decodeFrom, List.nil_append]
  rw [← hsplit, symbolOf?_codeBits hs]

theorem toUInt8_toNat (b : UInt8) : b.toNat.toUInt8 = b := by simp [Nat.toUInt8]

theorem toNat_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-- §5.2: the concatenated codes of an octet string decode to that string. -/
theorem decodeFrom_concatCodes (s : List UInt8) (r : List Bool) :
    decodeFrom (concatCodes s ++ r) [] = (s ++ ·) <$> decodeFrom r [] := by
  induction s with
  | nil => simp [concatCodes_nil]
  | cons b s ih =>
    have hb := toNat_lt b
    rw [concatCodes_cons, List.append_assoc, decodeFrom_code (by omega), ih]
    have hne : b.toNat ≠ eos := by unfold eos; omega
    simp only [hne, ↓reduceIte, toUInt8_toNat, Functor.map_map]
    rfl

/-- An incomplete code at the end is handled by the padding rules alone. -/
theorem decodeFrom_incomplete {p : List Bool} (hp : Incomplete p) :
    decodeFrom p [] = paddingResult p := by
  have := decodeFrom_absorb p [] [] (by simpa using hp)
  simpa [decodeFrom] using this

/-- §5.2: a string containing the EOS symbol is a decoding error. -/
theorem decodeFrom_eos (s : List UInt8) (r : List Bool) :
    decodeFrom (concatCodes s ++ (codeBits eos ++ r)) [] = .error .eos := by
  rw [decodeFrom_concatCodes, decodeFrom_code (by decide)]
  rfl

theorem paddingResult_ok {p : List Bool} {out : List UInt8} (h : paddingResult p = .ok out) :
    out = [] ∧ p.length ≤ 7 ∧ p = List.replicate p.length true := by
  unfold paddingResult at h
  split at h
  · cases h
  · split at h
    · rename_i h1 h2
      cases h
      have hpre := List.isPrefixOf_iff_prefix.mp h2
      rw [codeBits_eos] at hpre
      exact ⟨rfl, by omega, (List.prefix_replicate_iff.mp hpre).2⟩
    · cases h

/-- Soundness of the reference decoder: an accepted input is the concatenated codes of the
output followed by at most seven one bits. -/
theorem decodeFrom_ok {bits p : List Bool} {out : List UInt8} (hp : Incomplete p)
    (h : decodeFrom bits p = .ok out) :
    ∃ k, k ≤ 7 ∧ p ++ bits = concatCodes out ++ List.replicate k true := by
  induction bits generalizing p out with
  | nil =>
    obtain ⟨rfl, hlen, hrep⟩ := paddingResult_ok h
    exact ⟨p.length, hlen, by simpa [concatCodes_nil] using hrep⟩
  | cons b bs ih =>
    simp only [decodeFrom] at h
    split at h
    · rename_i s hs
      obtain ⟨hs257, hcode⟩ := symbolOf?_some hs
      split at h
      · cases h
      · rename_i hne
        cases hrest : decodeFrom bs [] with
        | error e => rw [hrest] at h; cases h
        | ok out' =>
          rw [hrest] at h
          cases h
          obtain ⟨k, hk, heq⟩ := ih incomplete_nil hrest
          refine ⟨k, hk, ?_⟩
          have hs256 : s < 256 := by unfold eos at hne; omega
          have hnat : s.toUInt8.toNat = s := by simp [Nat.toUInt8]; omega
          rw [concatCodes_cons, hnat, hcode, List.append_assoc]
          simp only [List.nil_append] at heq
          rw [← heq]
          simp
    · rename_i hs
      have hp' : Incomplete (p ++ [b]) := by
        intro s hs257 hpre
        rcases List.prefix_concat_iff.mp hpre with heq | hpre'
        · rw [← heq, symbolOf?_codeBits hs257] at hs
          cases hs
        · exact hp s hs257 hpre'
      obtain ⟨k, hk, heq⟩ := ih hp' h
      exact ⟨k, hk, by simpa using heq⟩

/-- §5.2, exactly: the reference decoder accepts `bits` with output `out` if and only if
`bits` is the concatenated codes of `out` followed by at most seven one bits (a prefix of
the EOS code). -/
theorem decodeBits_ok_iff (bits : List Bool) (out : List UInt8) :
    decodeBits bits = .ok out ↔
      ∃ k, k ≤ 7 ∧ bits = concatCodes out ++ List.replicate k true := by
  constructor
  · intro h
    simpa using decodeFrom_ok incomplete_nil h
  · rintro ⟨k, hk, rfl⟩
    unfold decodeBits
    rw [decodeFrom_concatCodes, decodeFrom_incomplete (incomplete_ones hk)]
    have hpre : (List.replicate k true).isPrefixOf (codeBits eos) = true := by
      rw [List.isPrefixOf_iff_prefix, codeBits_eos, List.prefix_replicate_iff]
      simp; omega
    simp only [paddingResult, hpre, show ¬ 7 < k by omega, ↓reduceIte, List.length_replicate]
    show Except.ok (out ++ []) = _
    rw [List.append_nil]

theorem decode_ok_iff (bs out : List UInt8) :
    decode bs = .ok out ↔
      ∃ k, k ≤ 7 ∧ toBits bs = concatCodes out ++ List.replicate k true :=
  decodeBits_ok_iff _ _

/-- §5.2: the exact rejection set. -/
theorem decode_error_iff (bs : List UInt8) :
    (∃ e, decode bs = .error e) ↔
      ¬ ∃ out k, k ≤ 7 ∧ toBits bs = concatCodes out ++ List.replicate k true := by
  constructor
  · rintro ⟨e, he⟩ ⟨out, k, hk, heq⟩
    rw [(decode_ok_iff bs out).mpr ⟨k, hk, heq⟩] at he
    cases he
  · intro hno
    cases h : decode bs with
    | error e => exact ⟨e, rfl⟩
    | ok out => exact absurd ⟨out, (decode_ok_iff bs out).mp h⟩ hno

/-- The concatenated codes plus at most seven one bits determine the string and the padding:
an accepted input has exactly one reading. -/
theorem concatCodes_padding_injective {s t : List UInt8} {k l : Nat} (hk : k ≤ 7) (hl : l ≤ 7)
    (h : concatCodes s ++ List.replicate k true = concatCodes t ++ List.replicate l true) :
    s = t ∧ k = l := by
  have hs := (decodeBits_ok_iff _ s).mpr ⟨k, hk, rfl⟩
  have ht := (decodeBits_ok_iff _ t).mpr ⟨l, hl, h⟩
  rw [hs] at ht
  cases ht
  refine ⟨rfl, ?_⟩
  have := congrArg List.length h
  simp at this
  exact this

theorem padding_eq_replicate (n : Nat) : padding n = List.replicate ((8 - n % 8) % 8) true := by
  unfold padding
  rw [codeBits_eos, List.take_replicate]
  congr 1
  omega

theorem length_padded (s : List UInt8) :
    (concatCodes s ++ padding (concatCodes s).length).length % 8 = 0 := by
  rw [List.length_append, padding_eq_replicate, List.length_replicate]
  omega

theorem toBits_encode (s : List UInt8) :
    toBits (encode s) = concatCodes s ++ padding (concatCodes s).length :=
  toBits_toOctets _ (length_padded s)

/-- §5.2 round trip: decoding the encoding of any octet string returns it. -/
theorem decode_encode (s : List UInt8) : decode (encode s) = .ok s := by
  rw [decode_ok_iff, toBits_encode, padding_eq_replicate]
  exact ⟨_, by omega, rfl⟩

/-- An accepted input is the encoding of the output: `encode` is the only encoder whose
output the reference decoder accepts, so an implementation's output `out` on `bs` agrees with
the reference exactly when `encode out = bs`. -/
theorem decode_eq_ok_iff_encode (bs out : List UInt8) : decode bs = .ok out ↔ encode out = bs := by
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := (decode_ok_iff bs out).mp h
    apply toBits_injective
    rw [toBits_encode, padding_eq_replicate, heq]
    have hlen := congrArg List.length heq
    rw [length_toBits, List.length_append, List.length_replicate] at hlen
    rw [show (8 - (concatCodes out).length % 8) % 8 = k by omega]
  · intro h
    rw [← h]
    exact decode_encode out

/-- The encoding has `⌈(total code bits) / 8⌉` octets. -/
theorem length_encode (s : List UInt8) :
    (encode s).length = ((concatCodes s).length + 7) / 8 := by
  unfold encode
  rw [length_toOctets, List.length_append, padding_eq_replicate, List.length_replicate]
  omega

/-- §5.2: an input whose bits are complete codes followed by an incomplete code `p` is decoded
by the padding rules applied to `p`. -/
theorem decodeBits_concat_incomplete (s : List UInt8) {p : List Bool} (hp : Incomplete p) :
    decodeBits (concatCodes s ++ p) = (s ++ ·) <$> paddingResult p := by
  unfold decodeBits
  rw [decodeFrom_concatCodes, decodeFrom_incomplete hp]

/-- §5.2: EOS after any complete codes is rejected, whatever follows. -/
theorem decodeBits_eos (s : List UInt8) (r : List Bool) :
    decodeBits (concatCodes s ++ codeBits eos ++ r) = .error .eos := by
  unfold decodeBits
  rw [List.append_assoc, decodeFrom_eos]

end Rfc7541.Huffman
