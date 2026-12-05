/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6455WebSocket.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith

/-!
# Laws of the frame specification

Masking is an involution (§5.3), network byte order round-trips, and `receive` reads back
exactly what `encode` writes for every frame that satisfies §5.2 and §5.5 and every masking
direction allowed by §5.1. These are properties of the specification alone.
-/

set_option autoImplicit false

namespace Rfc6455.Frame

theorem length_maskFrom (key : List UInt8) (j : Nat) (p : List UInt8) :
    (maskFrom key j p).length = p.length := by
  induction p generalizing j with
  | nil => rfl
  | cons b bs ih => simp [maskFrom, ih]

/-- §5.3: unmasking a masked payload with the same key and starting index restores it. -/
theorem maskFrom_maskFrom (key : List UInt8) (j : Nat) (p : List UInt8) :
    maskFrom key j (maskFrom key j p) = p := by
  induction p generalizing j with
  | nil => rfl
  | cons b bs ih =>
    simp only [maskFrom, ih, List.cons.injEq, and_true]
    rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- §5.3: masking is its own inverse. -/
theorem maskBytes_maskBytes (key p : List UInt8) : maskBytes key (maskBytes key p) = p :=
  maskFrom_maskFrom key 0 p

theorem length_maskBytes (key p : List UInt8) : (maskBytes key p).length = p.length :=
  length_maskFrom key 0 p

theorem length_be (k n : Nat) : (be k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem toNat_toUInt8_of_lt {m : Nat} (h : m < 256) : m.toUInt8.toNat = m := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

theorem foldl_be (k n acc : Nat) :
    (be k n).foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ k + n % 256 ^ k := by
  induction k generalizing acc with
  | zero => simp [be, Nat.mod_one]
  | succ k ih =>
    simp only [be, List.foldl_cons]
    rw [ih, toNat_toUInt8_of_lt (Nat.mod_lt _ (by decide)), Nat.pow_succ]
    have hm : n % (256 ^ k * 256) = n % 256 ^ k + 256 ^ k * (n / 256 ^ k % 256) :=
      Quic.Arith.mod_mul n _ _
    rw [hm, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
    rw [Nat.mul_comm (n / 256 ^ k % 256) (256 ^ k)]
    omega

/-- Network byte order round-trips below `256 ^ k`. -/
theorem beVal_be (k n : Nat) : beVal (be k n) = n % 256 ^ k := by
  simp [beVal, foldl_be]

theorem beVal_be_of_lt {k n : Nat} (h : n < 256 ^ k) : beVal (be k n) = n := by
  rw [beVal_be, Nat.mod_eq_of_lt h]

theorem lenCodeOf_cases (n : Nat) :
    (n ≤ 125 ∧ lenCodeOf n = n) ∨ (126 ≤ n ∧ n ≤ 65535 ∧ lenCodeOf n = 126) ∨
      (65536 ≤ n ∧ lenCodeOf n = 127) := by
  unfold lenCodeOf
  by_cases h1 : n ≤ 125
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · by_cases h2 : n ≤ 65535
    · exact Or.inr (Or.inl ⟨by omega, h2, by simp [h1, h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by simp [h1, h2]⟩)

/-- `encodeLen` always chooses the minimal encoding. -/
theorem minimalLength_lenCodeOf (fin : Bool) (rsv opcode : Nat) (masked : Bool) (n : Nat)
    (key : List UInt8) : (Header.mk fin rsv opcode masked (lenCodeOf n) n key).minimalLength = true := by
  unfold Header.minimalLength
  rcases lenCodeOf_cases n with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> simp only [e]
  · simp [show n ≠ 126 by omega, show n ≠ 127 by omega]
  · simp [h1]
  · simp [h1]

/-- The header `encode` writes satisfies §5.2 and §5.5 when the frame does. -/
theorem wellFormed_encodedHeader {fin : Bool} {opcode : Nat} {key : Option (List UInt8)}
    {n : Nat} (hop : knownOpcode opcode = true) (hn : n < 2 ^ 63)
    (hctl : isControl opcode = true → fin = true ∧ n ≤ 125) :
    (encodedHeader fin opcode key n).wellFormed = true := by
  have hmin := minimalLength_lenCodeOf fin 0 opcode key.isSome n (key.getD [])
  unfold Header.wellFormed encodedHeader
  simp only [hop, hmin, Bool.and_true, Bool.true_and, decide_true, decide_eq_true hn]
  cases hc : isControl opcode
  · rfl
  · obtain ⟨hf, hl⟩ := hctl hc; simp [hf, hl]

theorem lt_of_knownOpcode {op : Nat} (h : knownOpcode op = true) : op < 16 := by
  simp only [knownOpcode, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- The masked or plain payload `encode` writes after the header. -/
def body (key : Option (List UInt8)) (payload : List UInt8) : List UInt8 :=
  match key with
  | some k => maskBytes k payload
  | none => payload

theorem length_body (key : Option (List UInt8)) (payload : List UInt8) :
    (body key payload).length = payload.length := by
  cases key <;> simp [body, length_maskBytes]

theorem keyAndBody_eq (key : Option (List UInt8)) (payload : List UInt8) :
    keyAndBody key payload = key.getD [] ++ body key payload := by
  cases key <;> simp [keyAndBody, body]

/-- The extended payload length octets `encodeLen` writes. -/
def extBytes (n : Nat) : List UInt8 :=
  if n ≤ 125 then [] else if n ≤ 65535 then be 2 n else be 8 n

theorem encodeLen_eq (masked : Bool) (n : Nat) :
    encodeLen masked n = ((if masked then 128 else 0) + lenCodeOf n).toUInt8 :: extBytes n := by
  unfold encodeLen lenCodeOf extBytes
  by_cases h1 : n ≤ 125
  · simp [h1]
  · by_cases h2 : n ≤ 65535 <;> simp [h1, h2]

theorem length_extBytes (n : Nat) : (extBytes n).length = extLen (lenCodeOf n) := by
  rcases lenCodeOf_cases n with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩
  · rw [e]; simp [extBytes, h1, extLen, show n ≠ 126 by omega, show n ≠ 127 by omega]
  · rw [e]; simp [extBytes, show ¬ n ≤ 125 by omega, h2, extLen, length_be]
  · rw [e]; simp [extBytes, show ¬ n ≤ 125 by omega, show ¬ n ≤ 65535 by omega, extLen, length_be]

theorem lenCodeOf_lt (n : Nat) : lenCodeOf n < 128 := by
  rcases lenCodeOf_cases n with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> omega

theorem length_of_extBytes {n : Nat} (hn : n < 2 ^ 64) :
    (if extLen (lenCodeOf n) = 0 then lenCodeOf n else beVal (extBytes n)) = n := by
  rcases lenCodeOf_cases n with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩
  · rw [e]; simp [extLen, show n ≠ 126 by omega, show n ≠ 127 by omega]
  · rw [e]; simp [extLen, extBytes, show ¬ n ≤ 125 by omega, h2]
    exact beVal_be_of_lt (by omega)
  · rw [e]; simp [extLen, extBytes, show ¬ n ≤ 125 by omega, show ¬ n ≤ 65535 by omega]
    exact beVal_be_of_lt (by omega)

theorem toNat_flagByte (b : Bool) {c : Nat} (hc : c < 128) :
    ((if b then 128 else 0) + c).toUInt8.toNat = (if b then 128 else 0) + c := by
  apply toNat_toUInt8_of_lt; cases b <;> simp <;> omega

theorem flag_of_flagByte (b : Bool) {c : Nat} (hc : c < 128) :
    decide (((if b then 128 else 0) + c) / 128 = 1) = b := by
  cases b
  · exact decide_eq_false (by simp only [Bool.false_eq_true, ite_false]; omega)
  · exact decide_eq_true (by simp only [ite_true]; omega)

theorem low_of_flagByte (b : Bool) {c : Nat} (hc : c < 128) :
    ((if b then 128 else 0) + c) % 128 = c := by
  cases b <;> simp <;> omega

theorem length_keyGetD (key : Option (List UInt8)) (hk : ∀ k, key = some k → k.length = 4) :
    (key.getD []).length = keyLen key.isSome := by
  cases key with
  | none => rfl
  | some k => simp [keyLen, hk k rfl]

/-- §5.2: the header syntax reads back the header `encode` writes, leaving the body. -/
theorem parseHeader_encode (fin : Bool) {opcode : Nat} (key : Option (List UInt8))
    (payload rest : List UInt8) (hop : opcode < 16) (hn : payload.length < 2 ^ 64)
    (hk : ∀ k, key = some k → k.length = 4) :
    parseHeader (encode fin opcode key payload ++ rest) =
      some (encodedHeader fin opcode key payload.length, body key payload ++ rest) := by
  have hop' : opcode < 128 := by omega
  have hlc := lenCodeOf_lt payload.length
  have hkl := length_keyGetD key hk
  have hel := length_extBytes payload.length
  simp only [encode, encodeLen_eq, keyAndBody_eq, List.cons_append, parseHeader,
    toNat_flagByte _ hop', toNat_flagByte _ hlc, flag_of_flagByte _ hop', flag_of_flagByte _ hlc,
    low_of_flagByte _ hlc]
  have hrsv : ((if fin then 128 else 0) + opcode) / 16 % 8 = 0 := by cases fin <;> simp <;> omega
  have hop2 : ((if fin then 128 else 0) + opcode) % 16 = opcode := by cases fin <;> simp <;> omega
  have hlen : ¬ ((extBytes payload.length ++ (key.getD [] ++ body key payload) ++ rest).length <
      extLen (lenCodeOf payload.length) + keyLen key.isSome) := by
    simp only [List.length_append]; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hlen), hrsv, hop2]
  have hdrop : List.drop (extLen (lenCodeOf payload.length) + keyLen key.isSome)
      (extBytes payload.length ++ (key.getD [] ++ body key payload) ++ rest) =
      body key payload ++ rest := by
    rw [← hel, ← hkl, List.append_assoc, List.drop_append, List.drop_append]
    simp
  rw [hdrop]
  simp only [List.append_assoc, List.take_left' hel, List.drop_left' hel, List.take_left' hkl,
    length_of_extBytes hn, encodedHeader]

/-- §5.2-§5.5: a receiver reads back every frame a conforming sender writes: the header,
the original payload (unmasked), and exactly the octets of the frame. -/
theorem receiveWith_encode {ok : Header → Bool} (fin : Bool) {opcode : Nat}
    (key : Option (List UInt8)) (payload rest : List UInt8) (hop : opcode < 16)
    (hn : payload.length < 2 ^ 64) (hk : ∀ k, key = some k → k.length = 4)
    (hok : ok (encodedHeader fin opcode key payload.length) = true) :
    receiveWith ok (encode fin opcode key payload ++ rest) =
      .frame (encodedHeader fin opcode key payload.length) payload
        (encode fin opcode key payload).length := by
  unfold receiveWith
  rw [parseHeader_encode fin key payload rest hop hn hk]
  simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false]
  have hb := length_body key payload
  have e1 : (encodedHeader fin opcode key payload.length).length = payload.length := rfl
  rw [e1]
  have hlt : ¬ (body key payload ++ rest).length < payload.length := by
    simp only [List.length_append]; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
  have htake : (body key payload ++ rest).take payload.length = body key payload :=
    List.take_left' hb
  rw [htake]
  congr 1
  · cases key with
    | none => simp [unmask, encodedHeader, body]
    | some k => simp [unmask, encodedHeader, body, maskBytes_maskBytes]
  · have hkl := length_keyGetD key hk
    have hel := length_extBytes payload.length
    simp only [encode, encodeLen_eq, keyAndBody_eq, List.length_cons, List.length_append, hel,
      hkl, hb, Header.size, encodedHeader]
    omega

theorem receiveAny_encode (fin : Bool) {opcode : Nat} (key : Option (List UInt8))
    (payload rest : List UInt8) (hop : knownOpcode opcode = true) (hn : payload.length < 2 ^ 63)
    (hctl : isControl opcode = true → fin = true ∧ payload.length ≤ 125)
    (hk : ∀ k, key = some k → k.length = 4) :
    receiveAny (encode fin opcode key payload ++ rest) =
      .frame (encodedHeader fin opcode key payload.length) payload
        (encode fin opcode key payload).length :=
  receiveWith_encode fin key payload rest (lt_of_knownOpcode hop) (by omega) hk
    (wellFormed_encodedHeader hop hn hctl)

/-- A server receives every frame a conforming client writes (masked, §5.1). -/
theorem receive_server_encode (fin : Bool) {opcode : Nat} (k payload rest : List UInt8)
    (hop : knownOpcode opcode = true) (hn : payload.length < 2 ^ 63)
    (hctl : isControl opcode = true → fin = true ∧ payload.length ≤ 125) (hk : k.length = 4) :
    receive .server (encode fin opcode (some k) payload ++ rest) =
      .frame (encodedHeader fin opcode (some k) payload.length) payload
        (encode fin opcode (some k) payload).length := by
  apply receiveWith_encode fin (some k) payload rest (lt_of_knownOpcode hop) (by omega)
    (fun k' h => by cases h; exact hk)
  have hw := wellFormed_encodedHeader (key := some k) hop hn hctl
  simp only [Bool.and_eq_true]; exact ⟨hw, rfl⟩

/-- A client receives every frame a conforming server writes (unmasked, §5.1). -/
theorem receive_client_encode (fin : Bool) {opcode : Nat} (payload rest : List UInt8)
    (hop : knownOpcode opcode = true) (hn : payload.length < 2 ^ 63)
    (hctl : isControl opcode = true → fin = true ∧ payload.length ≤ 125) :
    receive .client (encode fin opcode none payload ++ rest) =
      .frame (encodedHeader fin opcode none payload.length) payload
        (encode fin opcode none payload).length := by
  apply receiveWith_encode fin none payload rest (lt_of_knownOpcode hop) (by omega)
    (fun k' h => by cases h)
  have hw := wellFormed_encodedHeader (key := none) hop hn hctl
  simp only [Bool.and_eq_true]; exact ⟨hw, rfl⟩

end Rfc6455.Frame
