/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Proxygen's Huffman codec against the RFC 7541 §5.2 reference codec of `Spec.lean`
(`Rfc7541.Huffman.encode` and `Rfc7541.Huffman.decode`).
-/
import FormalizedPapers.ComputerScience.IETF.RFC7541Huffman.Proxygen

namespace Rfc7541.Huffman.Proxygen

/-- `s_codesTable` and `s_bitsTable` are Appendix B rows 0 to 255. -/
theorem tables_eq_rfc : ∀ i, i < 256 →
    (codesTable.getD i 0).toNat = codeOf i ∧ (bitsTable.getD i 0).toNat = lenOf i := by
  decide +kernel

/-- The build performs no out-of-range access and allocates 14 super nodes, so
`superNodeIndex` fits in a byte and stays below the 46 rows of `table_`. -/
theorem buildTree_nodes : buildTree.map (·.2) = some 14 := by decide +kernel

/-- `HuffTree::decode` reports success whenever it returns: it has no failure path. -/
theorem decode_true {buf : List UInt8} {r : Bool × List UInt8} (h : decode buf = some r) :
    r.1 = true := by
  unfold decode at h
  cases hl : decodeLoop table buf (decodeFuel buf) ⟨0, 0, 0, 0, []⟩ with
  | none => rw [hl] at h; cases h
  | some st => rw [hl] at h; cases h; rfl

/-- The divergence witnesses below, checked by the kernel in one evaluation of the table. -/
theorem divergences :
    (Huffman.decode [0xff, 0xff, 0xff, 0xff] = .error .eos ∧
      decode [0xff, 0xff, 0xff, 0xff] = some (true, [0x00])) ∧
    (Huffman.decode [0xff, 0xff, 0xff, 0xfc] = .error .eos ∧
      decode [0xff, 0xff, 0xff, 0xfc] = some (true, [0x00, 0x58])) ∧
    (Huffman.decode [0xff] = .error .paddingTooLong ∧ decode [0xff] = some (true, []) ∧
      Huffman.decode [0x1f, 0xff] = .error .paddingTooLong ∧
      decode [0x1f, 0xff] = some (true, [0x61])) ∧
    (Huffman.decode [0x18] = .error .paddingNotEos ∧ decode [0x18] = some (true, [0x61, 0x61])) := by
  decide +kernel

/-- Divergence H1 (§5.2, EOS): thirty one-bits then two padding bits. The reference rejects
the string; Proxygen returns `true` with one NUL octet, which the input does not encode. -/
theorem eos_accepted :
    Huffman.decode [0xff, 0xff, 0xff, 0xff] = .error .eos ∧
      decode [0xff, 0xff, 0xff, 0xff] = some (true, [0x00]) := divergences.1

/-- Divergence H1 continued: after the EOS region Proxygen re-reads the same bits, here as
`X`, so the input yields two characters that no code sequence in it encodes. -/
theorem eos_reread :
    Huffman.decode [0xff, 0xff, 0xff, 0xfc] = .error .eos ∧
      decode [0xff, 0xff, 0xff, 0xfc] = some (true, [0x00, 0x58]) := divergences.2.1

/-- Divergence H2 (§5.2, padding longer than 7 bits): a full octet of padding, alone and
after `a`, is accepted. -/
theorem long_padding_accepted :
    Huffman.decode [0xff] = .error .paddingTooLong ∧ decode [0xff] = some (true, []) ∧
      Huffman.decode [0x1f, 0xff] = .error .paddingTooLong ∧
      decode [0x1f, 0xff] = some (true, [0x61]) := divergences.2.2.1

/-- Divergence H3 (§5.2, padding not a prefix of EOS): `a` (00011) then padding 000 is
decoded as `aa`, because Proxygen completes the zeros with one bits to a second `a`. -/
theorem zero_padding_decoded :
    Huffman.decode [0x18] = .error .paddingNotEos ∧ decode [0x18] = some (true, [0x61, 0x61]) :=
  divergences.2.2.2

/-! ### The encoder -/


theorem toBits_beOctets (w : UInt32) : toBits (beOctets w) = bitsOf w.toNat 32 := by
  simp only [beOctets, toBits_cons, toBits_nil, List.append_nil, octetBits_eq_bitsOf,
    UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  rw [bitsOf_mod_two_pow _ (Nat.le_refl 8), bitsOf_mod_two_pow _ (Nat.le_refl 8),
    bitsOf_mod_two_pow _ (Nat.le_refl 8), bitsOf_mod_two_pow _ (Nat.le_refl 8)]
  rw [show (32 : Nat) = 8 + 24 from rfl, bitsOf_split' _ 8 24, show (24 : Nat) = 8 + 16 from rfl,
    bitsOf_split' _ 8 16, show (16 : Nat) = 8 + 8 from rfl, bitsOf_split' _ 8 8]
  simp

/-- Invariant of the encode loop after the octets `p`: the octets written so far and the
`wbits` low bits of `w` are the concatenated codes. -/
def EncInv (st : EncodeState) (p : List UInt8) : Prop :=
  toBits st.out ++ bitsOf st.w.toNat st.wbits.toNat = concatCodes p ∧ st.wbits.toNat < 32 ∧
    st.w.toNat < 2 ^ st.wbits.toNat

theorem encodeStep_inv {st : EncodeState} {p : List UInt8} (ch : UInt8) (h : EncInv st p) :
    EncInv (encodeStep st ch) (p ++ [ch]) := by
  obtain ⟨hbits, hk, hW⟩ := h
  obtain ⟨hc, hb⟩ := tables_eq_rfc ch.toNat ch.toNat_lt
  have hlen := lenOf_bounds ch.toNat (by have := ch.toNat_lt; omega)
  have hclt := codeOf_lt ch.toNat (by have := ch.toNat_lt; omega)
  generalize hcode : codesTable.getD ch.toNat 0 = code at hc
  generalize hbt : bitsTable.getD ch.toNat 0 = bits at hb
  generalize hcv : codeOf ch.toNat = c at hc hclt
  generalize hbv : lenOf ch.toNat = b at hb hlen hclt
  have hcb : codeBits ch.toNat = bitsOf c b := by rw [codeBits, hcv, hbv]
  have hconcat : concatCodes (p ++ [ch]) = concatCodes p ++ bitsOf c b := by
    rw [concatCodes_append, concatCodes_cons, concatCodes_nil, List.append_nil, hcb]
  generalize hWv : st.w.toNat = W at hbits hW
  generalize hkv : st.wbits.toNat = k at hbits hk hW
  unfold encodeStep
  simp only [hcode, hbt]
  split
  · rename_i hlt
    rw [hkv, hb] at hlt
    have hsh : (st.w <<< bits.toUInt32).toNat = 2 ^ b * W := by
      rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hb, hWv, Nat.mod_eq_of_lt (by omega : b < 32),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      · rw [Nat.mul_comm]
      · calc W * 2 ^ b < 2 ^ k * 2 ^ b := Nat.mul_lt_mul_of_pos_right hW (Nat.two_pow_pos b)
          _ = 2 ^ (k + b) := (Nat.pow_add 2 k b).symm
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have hw' : ((st.w <<< bits.toUInt32) ||| code).toNat = 2 ^ b * W + c := by
      rw [UInt32.toNat_or, hsh, hc, ← Nat.two_pow_add_eq_or_of_lt hclt]
    have hk' : (st.wbits + bits).toNat = k + b := by
      rw [UInt8.toNat_add, hkv, hb, Nat.mod_eq_of_lt (by omega : k + b < 2 ^ 8)]
    refine ⟨?_, ?_, ?_⟩
    · show toBits st.out ++ bitsOf ((st.w <<< bits.toUInt32) ||| code).toNat (st.wbits + bits).toNat = _
      rw [hw', hk', bitsOf_two_pow_mul_add k hclt, ← List.append_assoc, hbits, hconcat]
    · show (st.wbits + bits).toNat < 32
      rw [hk']; omega
    · show ((st.w <<< bits.toUInt32) ||| code).toNat < 2 ^ (st.wbits + bits).toNat
      rw [hw', hk', Nat.pow_add, Nat.mul_comm (2 ^ k)]
      calc 2 ^ b * W + c < 2 ^ b * W + 2 ^ b := by omega
        _ = 2 ^ b * (W + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ b * 2 ^ k := Nat.mul_le_mul_left _ hW
  · rename_i hge
    rw [hkv, hb] at hge
    have hk2 : 2 ≤ k := by omega
    have hkb : (st.wbits + bits).toNat = k + b := by
      rw [UInt8.toNat_add, hkv, hb, Nat.mod_eq_of_lt (by omega : k + b < 2 ^ 8)]
    have hx : (st.wbits + bits - 32).toNat = k + b - 32 := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [hkb]; exact (by omega : 32 ≤ k + b))), hkb]
      rfl
    generalize hxv : k + b - 32 = x at hx
    have hbx : (bits - (st.wbits + bits - 32)).toNat = 32 - k := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [hx, hb]; omega)), hx, hb]; omega
    have hshr : c >>> x < 2 ^ (32 - k) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos x), ← Nat.pow_add,
        show 32 - k + x = b by omega]
      exact hclt
    have hw2 : ((st.w <<< (bits - (st.wbits + bits - 32)).toUInt32) |||
        (code >>> (st.wbits + bits - 32).toUInt32)).toNat = 2 ^ (32 - k) * W + (c >>> x) := by
      rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32,
        UInt8.toNat_toUInt32, hbx, hx, hc, hWv, Nat.mod_eq_of_lt (by omega : 32 - k < 32),
        Nat.mod_eq_of_lt (by omega : x < 32), Nat.shiftLeft_eq, Nat.mod_eq_of_lt, Nat.mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt hshr]
      calc W * 2 ^ (32 - k) < 2 ^ k * 2 ^ (32 - k) := Nat.mul_lt_mul_of_pos_right hW (Nat.two_pow_pos _)
        _ = 2 ^ 32 := by rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]
    have hm : (code &&& (((1 : UInt32) <<< (st.wbits + bits - 32).toUInt32) - 1)).toNat = c % 2 ^ x := by
      have h1 : ((1 : UInt32) <<< (st.wbits + bits - 32).toUInt32).toNat = 2 ^ x := by
        rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hx, Nat.mod_eq_of_lt (by omega : x < 32)]
        rw [show (1 : UInt32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))]
      rw [UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by
        rw [h1]; exact Nat.one_le_two_pow)), h1, hc]
      exact Nat.and_two_pow_sub_one_eq_mod c x
    refine ⟨?_, ?_, ?_⟩
    · show toBits (st.out ++ beOctets _) ++ bitsOf (code &&& _).toNat (st.wbits + bits - 32).toNat = _
      have happ := bitsOf_two_pow_mul_add (a := W) k hshr
      rw [show k + (32 - k) = 32 by omega] at happ
      have hsplit := bitsOf_split c (32 - k) x
      rw [show 32 - k + x = b by omega] at hsplit
      rw [hm, hx, toBits_append, toBits_beOctets, hw2, happ, hconcat, ← hbits, hsplit]
      simp only [List.append_assoc]
    · show (st.wbits + bits - 32).toNat < 32
      rw [hx]; omega
    · show (code &&& _).toNat < 2 ^ (st.wbits + bits - 32).toNat
      rw [hm, hx]; exact Nat.mod_lt _ (Nat.two_pow_pos x)

theorem foldl_encodeStep_inv : ∀ (l : List UInt8) (st : EncodeState) (p : List UInt8),
    EncInv st p → EncInv (l.foldl encodeStep st) (p ++ l)
  | [], st, p, h => by simpa using h
  | ch :: l, st, p, h => by
    rw [List.foldl_cons, show p ++ ch :: l = (p ++ [ch]) ++ l by simp]
    exact foldl_encodeStep_inv l _ _ (encodeStep_inv ch h)

theorem encInv_init : EncInv ⟨0, 0, 0, []⟩ [] := ⟨rfl, by decide, by decide⟩

/-- `HuffTree::encode` writes exactly the §5.2 encoding: the concatenated codes, padded with
one bits to an octet boundary. -/
theorem encode_eq_spec (literal : List UInt8) : (encode literal).1 = Huffman.encode literal := by
  have hinv := foldl_encodeStep_inv literal ⟨0, 0, 0, []⟩ [] encInv_init
  rw [List.nil_append] at hinv
  unfold encode
  generalize literal.foldl encodeStep ⟨0, 0, 0, []⟩ = st at hinv ⊢
  obtain ⟨hbits, hk, hW⟩ := hinv
  generalize hn : (concatCodes literal).length = n
  have hlen := congrArg List.length hbits
  rw [List.length_append, length_toBits, length_bitsOf, hn] at hlen
  generalize hWv : st.w.toNat = W at hbits hW
  generalize hkv : st.wbits.toNat = k at hbits hk hW hlen
  -- after the padding block: `w'` holds `K` bits, a multiple of 8
  obtain ⟨w', K, hpad, hKbits, hK8, hK32, hw'⟩ : ∃ (w' : UInt32) (K : UInt8),
      (if st.wbits &&& 7 ≠ 0 then
        ((st.w <<< (8 - (st.wbits &&& 7)).toUInt32) |||
          (((1 : UInt32) <<< (8 - (st.wbits &&& 7)).toUInt32) - 1), st.wbits + (8 - (st.wbits &&& 7)))
       else (st.w, st.wbits)) = (w', K) ∧
      toBits st.out ++ bitsOf w'.toNat K.toNat =
        concatCodes literal ++ List.replicate ((8 - n % 8) % 8) true ∧
      K.toNat % 8 = 0 ∧ K.toNat ≤ 32 ∧ w'.toNat < 2 ^ K.toNat := by
    have hand : (st.wbits &&& 7).toNat = k % 8 := by
      rw [UInt8.toNat_and, hkv, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    by_cases h7 : st.wbits &&& 7 ≠ 0
    · have hk8 : k % 8 ≠ 0 := by
        intro h0; apply h7; apply UInt8.toNat_inj.mp; rw [hand, h0]; rfl
      have hpb : (8 - (st.wbits &&& 7)).toNat = 8 - k % 8 := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [hand]; exact
          (by omega : k % 8 ≤ 8))), hand]; rfl
      generalize hpv : 8 - k % 8 = pb at hpb
      have hones : (((1 : UInt32) <<< (8 - (st.wbits &&& 7)).toUInt32) - 1).toNat = 2 ^ pb - 1 := by
        have h1 : ((1 : UInt32) <<< (8 - (st.wbits &&& 7)).toUInt32).toNat = 2 ^ pb := by
          rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hpb, Nat.mod_eq_of_lt (by omega : pb < 32),
            show (1 : UInt32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))]
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; exact Nat.one_le_two_pow)),
          h1]; rfl
      have hlt : W * 2 ^ pb < 2 ^ 32 :=
        calc W * 2 ^ pb < 2 ^ k * 2 ^ pb := Nat.mul_lt_mul_of_pos_right hW (Nat.two_pow_pos pb)
          _ = 2 ^ (k + pb) := (Nat.pow_add 2 k pb).symm
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      have hones_lt : 2 ^ pb - 1 < 2 ^ pb := by have := Nat.one_le_two_pow (n := pb); omega
      have hwv : ((st.w <<< (8 - (st.wbits &&& 7)).toUInt32) |||
          (((1 : UInt32) <<< (8 - (st.wbits &&& 7)).toUInt32) - 1)).toNat = 2 ^ pb * W + (2 ^ pb - 1) := by
        rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hpb, hWv,
          Nat.mod_eq_of_lt (by omega : pb < 32), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, hones,
          Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hones_lt]
      have hKv : (st.wbits + (8 - (st.wbits &&& 7))).toNat = k + pb := by
        rw [UInt8.toNat_add, hkv, hpb, Nat.mod_eq_of_lt (by omega)]
      refine ⟨(st.w <<< (8 - (st.wbits &&& 7)).toUInt32) |||
          (((1 : UInt32) <<< (8 - (st.wbits &&& 7)).toUInt32) - 1), st.wbits + (8 - (st.wbits &&& 7)),
        by simp only [h7, ne_eq, not_false_eq_true, ↓reduceIte], ?_, ?_, ?_, ?_⟩
      · rw [hwv, hKv, bitsOf_two_pow_mul_add k hones_lt, bitsOf_two_pow_sub_one, ← List.append_assoc,
          hbits, show (8 - n % 8) % 8 = pb by omega]
      · rw [hKv]; omega
      · rw [hKv]; omega
      · rw [hwv, hKv, Nat.pow_add, Nat.mul_comm (2 ^ k)]
        calc 2 ^ pb * W + (2 ^ pb - 1) < 2 ^ pb * W + 2 ^ pb := by omega
          _ = 2 ^ pb * (W + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ pb * 2 ^ k := Nat.mul_le_mul_left _ hW
    · have hk8 : k % 8 = 0 := by
        rw [← hand]; simp only [ne_eq, Decidable.not_not] at h7; rw [h7]; rfl
      refine ⟨st.w, st.wbits, by simp only [h7, ↓reduceIte], ?_, ?_, ?_, ?_⟩
      · rw [hWv, hkv, hbits, show (8 - n % 8) % 8 = 0 by omega, List.replicate_zero, List.append_nil]
      · rw [hkv]; exact hk8
      · rw [hkv]; omega
      · rw [hWv, hkv]; exact hW
  simp only [hpad]
  apply toBits_injective
  rw [toBits_encode, padding_eq_replicate, hn]
  split
  · rename_i hpos
    have hKpos : 0 < K.toNat := UInt8.lt_iff_toNat_lt.mp hpos
    have hsh : (w' <<< (32 - K).toUInt32).toNat = 2 ^ (32 - K.toNat) * w'.toNat + 0 := by
      have hsub : (32 - K).toNat = 32 - K.toNat :=
        UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by exact (by omega : K.toNat ≤ 32)))
      rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hsub,
        Nat.mod_eq_of_lt (show 32 - K.toNat < 32 by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt, Nat.mul_comm, Nat.add_zero]
      calc w'.toNat * 2 ^ (32 - K.toNat) < 2 ^ K.toNat * 2 ^ (32 - K.toNat) :=
            Nat.mul_lt_mul_of_pos_right hw' (Nat.two_pow_pos _)
        _ = 2 ^ 32 := by rw [← Nat.pow_add, show K.toNat + (32 - K.toNat) = 32 by omega]
    have hbytes : (K >>> 3).toNat = K.toNat / 8 := by
      rw [UInt8.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h32 := bitsOf_two_pow_mul_add (a := w'.toNat) (b := 0) (k := 32 - K.toNat) K.toNat
      (Nat.two_pow_pos _)
    rw [show K.toNat + (32 - K.toNat) = 32 by omega] at h32
    rw [toBits_append, toBits_take, toBits_beOctets, hsh, h32, hbytes,
      show 8 * (K.toNat / 8) = K.toNat by omega, List.take_left' (length_bitsOf _ _)]
    exact hKbits
  · rename_i hzero
    have hK0 : K.toNat = 0 := by
      have h0 : ¬ 0 < K.toNat := fun h => hzero (UInt8.lt_iff_toNat_lt.mpr h)
      omega
    simpa [hK0, bitsOf] using hKbits

end Rfc7541.Huffman.Proxygen
