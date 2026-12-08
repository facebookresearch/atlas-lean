/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.NtsKe

/-!
# Relation: NTS-KE records (RFC 8915 §4) vs `records.go` and `server.go`

The record codec is Figure 2 (`marshalRecords_eq`, `parseRecords_encode`); `readMessage`
accepts every well-formed request that ends at its first End of Message and fits in 64 KiB
(`readMessage_encode`), so every well-formed request of at most 1024 octets whose only End
of Message is its last record (§4 MUST, `readMessage_1024`). `validateRequest`
accepts only requests with exactly one Next Protocol record offering NTPv4, exactly one
AEAD record containing the chosen algorithm, an End of Message, and no unrecognized
critical record (`validateRequest_sound`). Divergences are in `NtpTest.NtsKe`.
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

theorem typeWord_eq {r : Record} (h : r.type < 32768) :
    typeWord r = (if r.critical then 32768 else 0) + r.type := by
  have hm : r.type &&& typeMask = r.type := by
    rw [show typeMask = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  unfold typeWord
  cases r.critical
  · simp [hm]
  · simp only [ite_true, hm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 15) h 1
    rw [Nat.mul_one] at this
    rw [show criticalBit = 2 ^ 15 from rfl, Nat.or_comm, ← this]

/-- `MarshalRecords` writes Figure 2 for every well-formed record list. -/
theorem marshalRecords_eq {rs : List Record} (h : ∀ r ∈ rs, r.WellFormed) :
    marshalRecords rs = .ok (encodeRecords rs) := by
  unfold marshalRecords
  have hn : rs.findSome? (fun r =>
      if maxBodyLen < r.body.length then some KeError.bodyTooLarge
      else if typeMask < r.type then some KeError.typeTooLarge else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    obtain ⟨h1, h2⟩ := h r hr
    unfold maxBodyLen typeMask
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hn]
  unfold encodeRecords
  congr 2
  apply List.map_congr_left
  intro r hr
  rw [typeWord_eq (h r hr).1]
  rfl

theorem testBit_and_ne {x n : Nat} : (x &&& 2 ^ n ≠ 0) ↔ x.testBit n = true := by
  constructor
  · intro h
    cases hb : x.testBit n
    · exfalso; apply h
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : n = j
      · subst hj; rw [hb]; rfl
      · rw [decide_eq_false hj, Bool.and_false]
    · rfl
  · intro h h0
    have := congrArg (Nat.testBit · n) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, h, decide_true] at this
    contradiction

/-- The decoder recovers the Critical Bit and the type from Figure 2's first word. -/
theorem decode_typeWord (c : Bool) {t : Nat} (h : t < 32768) :
    ((((if c then 32768 else 0) + t) &&& criticalBit != 0) = c) ∧
      ((if c then 32768 else 0) + t) &&& typeMask = t := by
  have hw : (if c then 32768 else 0) + t = 2 ^ 15 * (if c then 1 else 0) + t := by
    cases c <;> simp
  rw [hw]
  constructor
  · have hb := Nat.testBit_two_pow_mul_add (i := 15) (if c then 1 else 0) h 15
    rw [ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Nat.testBit_zero] at hb
    rw [show criticalBit = 2 ^ 15 from rfl]
    cases c
    · have : ¬ ((2 ^ 15 * (if false = true then 1 else 0) + t) &&& 2 ^ 15 ≠ 0) := by
        rw [testBit_and_ne, hb]; decide
      simp only [bne, Bool.not_eq_false']
      exact (beq_iff_eq.mpr (Decidable.of_not_not this))
    · have : (2 ^ 15 * (if true = true then 1 else 0) + t) &&& 2 ^ 15 ≠ 0 := by
        rw [testBit_and_ne, hb]; decide
      simp only [bne, Bool.not_eq_true']
      exact beq_eq_false_iff_ne.mpr this
  · rw [show typeMask = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem encode_cons (r : Record) (h : r.WellFormed) :
    ∃ a0 a1 a2 a3, r.encode = a0 :: a1 :: a2 :: a3 :: r.body ∧
      beNat [a0, a1] = (if r.critical then 32768 else 0) + r.type ∧
      beNat [a2, a3] = r.body.length := by
  obtain ⟨ht, hl⟩ := h
  refine ⟨UInt8.ofNat (((if r.critical then 32768 else 0) + r.type) / 256 ^ 1),
    UInt8.ofNat (((if r.critical then 32768 else 0) + r.type) / 256 ^ 0),
    UInt8.ofNat (r.body.length / 256 ^ 1), UInt8.ofNat (r.body.length / 256 ^ 0), rfl, ?_, ?_⟩
  · have := beNat_beBytes 2 ((if r.critical then 32768 else 0) + r.type)
    simp only [beBytes] at this
    rw [this]; exact Nat.mod_eq_of_lt (by cases r.critical <;> simp <;> omega)
  · have := beNat_beBytes 2 r.body.length; simp only [beBytes] at this
    rw [this]; exact Nat.mod_eq_of_lt (by simpa using hl)

theorem drop_four_add (a0 a1 a2 a3 : UInt8) (l : List UInt8) (n : Nat) :
    (a0 :: a1 :: a2 :: a3 :: l).drop (4 + n) = l.drop n := by
  rw [Nat.add_comm]; rfl

theorem recordLoop_step (fuel : Nat) (a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (acc : List Record) (hle : beNat [a2, a3] ≤ rest.length) :
    recordLoop (fuel + 1) (a0 :: a1 :: a2 :: a3 :: rest) acc =
      recordLoop fuel (rest.drop (beNat [a2, a3]))
        (acc ++ [⟨beNat [a0, a1] &&& criticalBit != 0, beNat [a0, a1] &&& typeMask,
          rest.take (beNat [a2, a3])⟩]) := by
  have h1 : ¬ (rest.length + 1 + 1 + 1 + 1 < 4) := by omega
  have h2 : ¬ (rest.length + 1 + 1 + 1 + 1 < 4 + beNat [a2, a3]) := by omega
  simp only [recordLoop, List.length_cons, recordHeaderLen, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [ite_eq_right h1, ite_eq_right h2, drop_four_add]

theorem recordLoop_encode (rs : List Record) (h : ∀ r ∈ rs, r.WellFormed) :
    ∀ (fuel : Nat) (acc : List Record) (rest : List UInt8),
      (encodeRecords rs ++ rest).length ≤ fuel → ∃ fuel', rest.length ≤ fuel' ∧
      recordLoop fuel (encodeRecords rs ++ rest) acc = recordLoop fuel' rest (acc ++ rs) := by
  induction rs with
  | nil => intro fuel acc rest hf; exact ⟨fuel, by simpa [encodeRecords] using hf, by simp [encodeRecords]⟩
  | cons r rs ih =>
    intro fuel acc rest hf
    obtain ⟨a0, a1, a2, a3, he, h01, h23⟩ := encode_cons r (h r (by simp))
    have hfl : encodeRecords (r :: rs) = a0 :: a1 :: a2 :: a3 :: (r.body ++ encodeRecords rs) := by
      simp only [encodeRecords, List.map_cons, List.flatten_cons, he]; rfl
    rw [hfl] at hf ⊢
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.cons_append]
    rw [recordLoop_step fuel' a0 a1 a2 a3 _ acc (by simp; omega)]
    have hd : (r.body ++ encodeRecords rs ++ rest).drop (beNat [a2, a3]) = encodeRecords rs ++ rest := by
      rw [h23, List.append_assoc, List.drop_left]
    have htk : (r.body ++ encodeRecords rs ++ rest).take (beNat [a2, a3]) = r.body := by
      rw [h23, List.append_assoc, List.take_left]
    obtain ⟨d1, d2⟩ := decode_typeWord r.critical (h r (by simp)).1
    rw [hd, htk, h01, d1, d2]
    obtain ⟨f2, hf2, heq⟩ := ih (fun x hx => h x (by simp [hx])) fuel' _ rest
      (by simp at hf ⊢; omega)
    refine ⟨f2, hf2, ?_⟩
    rw [heq]
    simp

/-- `Parse` reads back every well-formed record list. -/
theorem parseRecords_encode {rs : List Record} (h : ∀ r ∈ rs, r.WellFormed) :
    parseRecords (encodeRecords rs) = .ok rs := by
  unfold parseRecords
  obtain ⟨f, _, heq⟩ := recordLoop_encode rs h (encodeRecords rs).length [] [] (by simp)
  simp only [List.append_nil] at heq
  rw [heq]
  cases f <;> simp [recordLoop]

theorem take_four_cons (a0 a1 a2 a3 : UInt8) (l : List UInt8) :
    (a0 :: a1 :: a2 :: a3 :: l).take 4 = [a0, a1, a2, a3] := rfl

theorem encode_length (r : Record) : r.encode.length = 4 + r.body.length := by
  simp [Record.encode, length_beBytes]; omega

theorem readLoop_step (fuel : Nat) (a0 a1 a2 a3 : UInt8) (l buf : List UInt8)
    (total maxCap : Nat) (hcap : total + 4 + beNat [a2, a3] ≤ maxCap)
    (hle : beNat [a2, a3] ≤ l.length) :
    readLoop (fuel + 1) (a0 :: a1 :: a2 :: a3 :: l) buf total maxCap =
      if beNat [a0, a1] &&& typeMask = 0 then
        match parseRecords (buf ++ [a0, a1, a2, a3] ++ l.take (beNat [a2, a3])) with
        | .ok rs => .ok (rs, l.drop (beNat [a2, a3]))
        | .error e => .error e
      else readLoop fuel (l.drop (beNat [a2, a3]))
        (buf ++ [a0, a1, a2, a3] ++ l.take (beNat [a2, a3])) (total + 4 + beNat [a2, a3]) maxCap := by
  have h1 : ¬ (l.length + 1 + 1 + 1 + 1 < 4) := by omega
  have h2 : ¬ (maxCap < total + 4 + beNat [a2, a3]) := by omega
  have h3 : ¬ (l.length < beNat [a2, a3]) := by omega
  simp only [readLoop, recordHeaderLen, List.length_cons, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, drop_four_add]
  rfl

/-- `readMessage` accepts a well-formed request whose only End of Message is its last
record and which fits in `maxCap` octets, and leaves the stream after it unread. -/
theorem readLoop_encode (rs : List Record) (hw : ∀ r ∈ rs, r.WellFormed)
    (heom : ∀ r ∈ rs.dropLast, r.type ≠ 0) (hlast : ∃ r, rs.getLast? = some r ∧ r.type = 0) :
    ∀ (done : List Record) (fuel total maxCap : Nat) (rest : List UInt8),
      (∀ r ∈ done, r.WellFormed) → rs.length ≤ fuel →
      total + (encodeRecords rs).length ≤ maxCap →
      readLoop fuel (encodeRecords rs ++ rest) (encodeRecords done) total maxCap =
        .ok (done ++ rs, rest) := by
  induction rs with
  | nil => obtain ⟨r, hr, _⟩ := hlast; simp at hr
  | cons r rs ih =>
    intro done fuel total maxCap rest hd hf hcap
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by clear hlast; simp at hf; omega⟩
    have hlen : (encodeRecords (r :: rs)).length =
        4 + r.body.length + (encodeRecords rs).length := by
      have : encodeRecords (r :: rs) = r.encode ++ encodeRecords rs := rfl
      rw [this, List.length_append, encode_length]
    obtain ⟨a0, a1, a2, a3, he, h01, h23⟩ := encode_cons r (hw r (by simp))
    have hfl : encodeRecords (r :: rs) ++ rest =
        a0 :: a1 :: a2 :: a3 :: (r.body ++ (encodeRecords rs ++ rest)) := by
      simp only [encodeRecords, List.map_cons, List.flatten_cons, he]; simp
    have hb1 : total + 4 + beNat [a2, a3] ≤ maxCap := by clear h01 hlast; rw [h23]; omega
    have hb2 : beNat [a2, a3] ≤ (r.body ++ (encodeRecords rs ++ rest)).length := by
      clear h01; rw [h23]; simp
    rw [hfl, readLoop_step fuel' a0 a1 a2 a3 _ _ total maxCap hb1 hb2]
    obtain ⟨d1, d2⟩ := decode_typeWord r.critical (hw r (by simp)).1
    have hbuf : encodeRecords done ++ [a0, a1, a2, a3] ++
        (r.body ++ (encodeRecords rs ++ rest)).take (beNat [a2, a3]) =
        encodeRecords (done ++ [r]) := by
      rw [h23, List.take_left]; simp [encodeRecords, he]
    have hrest : (r.body ++ (encodeRecords rs ++ rest)).drop (beNat [a2, a3]) =
        encodeRecords rs ++ rest := by rw [h23]; exact List.drop_left
    rw [hbuf, hrest, h01, d2]
    have hd' : ∀ x ∈ done ++ [r], x.WellFormed := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · simp at hx; subst hx; exact hw x (by simp)
    by_cases ht : r.type = 0
    · rw [ite_eq_left ht]
      have hnil : rs = [] := by
        cases rs with
        | nil => rfl
        | cons x xs => exact absurd ht (heom r (by simp))
      subst hnil
      rw [parseRecords_encode hd']
      simp [encodeRecords]
    · rw [ite_eq_right ht]
      have hrs : rs ≠ [] := by
        intro hn; subst hn
        obtain ⟨x, hx, hx0⟩ := hlast
        simp at hx; subst hx; exact ht hx0
      have hlast' : ∃ x, rs.getLast? = some x ∧ x.type = 0 := by
        obtain ⟨x, hx, hx0⟩ := hlast
        refine ⟨x, ?_, hx0⟩
        cases rs with
        | nil => exact absurd rfl hrs
        | cons y ys => rw [List.getLast?_cons_cons] at hx; exact hx
      have heom' : ∀ x ∈ rs.dropLast, x.type ≠ 0 := fun x hx =>
        heom x (by rw [List.dropLast_cons_of_ne_nil hrs]; exact List.mem_cons_of_mem _ hx)
      have hf' : rs.length ≤ fuel' := by clear ht hrs d1 d2 hlast hlast'; simp at hf; omega
      have hc' : total + 4 + beNat [a2, a3] + (encodeRecords rs).length ≤ maxCap := by
        clear ht hrs d1 d2 hlast hlast'; rw [h23]; omega
      have := ih (fun x hx => hw x (by simp [hx])) heom' hlast' (done ++ [r]) fuel'
        (total + 4 + beNat [a2, a3]) maxCap rest hd' hf' hc'
      rw [this]; simp

theorem encodeRecords_length_ge (rs : List Record) : rs.length * 4 ≤ (encodeRecords rs).length := by
  induction rs with
  | nil => simp [encodeRecords]
  | cons r rs ih =>
    have : encodeRecords (r :: rs) = r.encode ++ encodeRecords rs := rfl
    rw [this, List.length_append, encode_length, List.length_cons]
    omega

/-- `readMessage` accepts every well-formed request whose only End of Message is its last
record and which fits in 64 KiB, and leaves the stream after it unread. -/
theorem readMessage_encode (rs : List Record) (hw : ∀ r ∈ rs, r.WellFormed)
    (heom : ∀ r ∈ rs.dropLast, r.type ≠ 0) (hlast : ∃ r, rs.getLast? = some r ∧ r.type = 0)
    (hsize : (encodeRecords rs).length ≤ maxMessageSize) (rest : List UInt8) :
    readMessage (encodeRecords rs ++ rest) maxMessageSize = .ok (rs, rest) := by
  have hl : rs.length ≤ (encodeRecords rs ++ rest).length + 1 := by
    have := encodeRecords_length_ge rs
    clear hlast; simp only [List.length_append]; omega
  have := readLoop_encode rs hw heom hlast [] _ 0 maxMessageSize rest (by simp) hl
    (by clear hlast; omega)
  unfold readMessage
  have h' : encodeRecords ([] : List Record) = [] := rfl
  rw [h', List.nil_append] at this
  exact this

/-- §4: "servers MUST accept requests of at least 1024 octets". -/
theorem readMessage_1024 (rs : List Record) (hw : ∀ r ∈ rs, r.WellFormed)
    (heom : ∀ r ∈ rs.dropLast, r.type ≠ 0) (hlast : ∃ r, rs.getLast? = some r ∧ r.type = 0)
    (hsize : (encodeRecords rs).length ≤ 1024) (rest : List UInt8) :
    readMessage (encodeRecords rs ++ rest) maxMessageSize = .ok (rs, rest) :=
  readMessage_encode rs hw heom hlast (by clear hlast; unfold maxMessageSize; omega) rest

/-! ## Request validation -/

theorem parseUint16s_go (b : List UInt8) (h : b.length % 2 = 0) :
    u16s b = some (parseUint16s.go b) := by
  match b, h with
  | [], _ => rfl
  | [_], h => simp at h
  | a :: c :: rest, h =>
    simp only [u16s, parseUint16s.go]
    rw [parseUint16s_go rest (by simp at h; omega)]
    rfl

theorem u16s_odd (b : List UInt8) (h : b.length % 2 = 1) : u16s b = none := by
  match b, h with
  | [], h => simp at h
  | [_], _ => rfl
  | a :: c :: rest, h =>
    simp only [u16s]
    rw [u16s_odd rest (by simp at h; omega)]
    rfl

/-- `ParseUint16s` is the §4.1.2 body reading. -/
theorem parseUint16s_eq (b : List UInt8) : (parseUint16s b).toOption = u16s b := by
  unfold parseUint16s
  by_cases h : b.length % 2 = 0
  · rw [ite_eq_right (by omega), parseUint16s_go b h]; rfl
  · rw [ite_eq_left h]
    rw [u16s_odd b (by omega)]; rfl

/-- Types `validateRequest` handles by name (§4.1 types 0 to 7 and 1024). -/
def recognized (t : Nat) : Bool := decide (t ≤ 7 ∨ t = 1024)

/-- What `validateRequest`'s state records about the records `done` it has passed. -/
def KeInv (done : List Record) (st : KeState) : Prop :=
  (st.sawNextProto = true ↔ countRec recNextProtocol done = 1) ∧
  countRec recNextProtocol done ≤ 1 ∧
  (st.sawAEAD = true ↔ countRec recAEAD done = 1) ∧ countRec recAEAD done ≤ 1 ∧
  (st.ntpv4 = true → ∃ r ∈ done, r.type = recNextProtocol ∧
    ∃ ids, u16s r.body = some ids ∧ 0 ∈ ids) ∧
  (st.sawAEAD = true → ∃ r ∈ done, r.type = recAEAD ∧ u16s r.body = some st.clientAEAD) ∧
  (st.sawEOM = true → ∃ r ∈ done, r.type = recEndOfMessage) ∧
  (∀ r ∈ done, r.critical = true → recognized r.type = true)

theorem countRec_append (t : Nat) (l : List Record) (r : Record) :
    countRec t (l ++ [r]) = countRec t l + (if r.type = t then 1 else 0) := by
  unfold countRec
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : r.type = t
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem keInv_init : KeInv [] KeState.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [KeState.init, countRec]

theorem count_zero_of' {b : Bool} {n : Nat} (hb : b = false) (h : b = true ↔ n = 1)
    (h1 : n ≤ 1) : n = 0 := by
  have : ¬ n = 1 := fun hn => by rw [← h] at hn; rw [hb] at hn; contradiction
  omega

theorem mem_append_singleton {α : Type} {x r : α} {l : List α} (h : x ∈ l ++ [r]) :
    x ∈ l ∨ x = r := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_singleton.mp h)

/-- A record that leaves the state's flags and lists unchanged keeps the invariant. -/
theorem keInv_skip {done : List Record} {st : KeState} {r : Record} (hi : KeInv done st)
    (h1 : r.type ≠ recNextProtocol) (h4 : r.type ≠ recAEAD)
    (hc : r.critical = true → recognized r.type = true) : KeInv (done ++ [r]) st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [countRec_append, ite_eq_right h1, Nat.add_zero]; exact a1
  · rw [countRec_append, ite_eq_right h1, Nat.add_zero]; exact a2
  · rw [countRec_append, ite_eq_right h4, Nat.add_zero]; exact a3
  · rw [countRec_append, ite_eq_right h4, Nat.add_zero]; exact a4
  · intro h; obtain ⟨x, hx, hx'⟩ := a5 h; exact ⟨x, List.mem_append_left _ hx, hx'⟩
  · intro h; obtain ⟨x, hx, hx'⟩ := a6 h; exact ⟨x, List.mem_append_left _ hx, hx'⟩
  · intro h; obtain ⟨x, hx, hx'⟩ := a7 h; exact ⟨x, List.mem_append_left _ hx, hx'⟩
  · intro x hx hcx
    rcases mem_append_singleton hx with hx | rfl
    · exact a8 x hx hcx
    · exact hc hcx

theorem validateLoop_inv : ∀ (rs : List Record) (st : KeState) (done : List Record),
    KeInv done st → ∀ st', validateLoop rs st = .ok st' → KeInv (done ++ rs) st' := by
  intro rs
  induction rs with
  | nil => intro st done hi st' h; simp only [validateLoop, Except.ok.injEq] at h; subst h; simpa using hi
  | cons r rs ih =>
    intro st done hi st' h
    have hrec : ∀ st1, KeInv (done ++ [r]) st1 → validateLoop rs st1 = .ok st' →
        KeInv (done ++ r :: rs) st' := fun st1 hi1 hl => by
      have := ih st1 (done ++ [r]) hi1 st' hl
      simpa using this
    by_cases t0 : r.type = 0
    · simp only [validateLoop, ite_eq_left t0] at h
      refine hrec _ ?_ h
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := keInv_skip hi (by rw [t0]; decide)
        (by rw [t0]; decide) (fun _ => by rw [t0]; rfl)
      exact ⟨a1, a2, a3, a4, a5, a6, fun _ => ⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl), t0⟩, a8⟩
    by_cases t1 : r.type = 1
    · simp only [validateLoop, ite_eq_right t0, ite_eq_left t1] at h
      split at h
      · contradiction
      · rename_i hs
        split at h
        · contradiction
        · rename_i ids hp
          refine hrec _ ?_ h
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hi
          have hn0 := count_zero_of' (by simpa using hs) a1 a2
          have hu : u16s r.body = some ids := by
            have := parseUint16s_eq r.body; rw [hp] at this; exact this.symm
          refine ⟨?_, ?_, ?_, ?_, ?_, fun h' => let ⟨x, hx, hx'⟩ := a6 h'
            ⟨x, List.mem_append_left _ hx, hx'⟩, ?_, ?_⟩
          · rw [countRec_append, ite_eq_left (show r.type = recNextProtocol from t1), hn0]
            exact ⟨fun _ => rfl, fun _ => rfl⟩
          · rw [countRec_append, ite_eq_left (show r.type = recNextProtocol from t1), hn0]
            exact Nat.le_refl _
          · rw [countRec_append, ite_eq_right (by rw [t1]; decide), Nat.add_zero]; exact a3
          · rw [countRec_append, ite_eq_right (by rw [t1]; decide), Nat.add_zero]; exact a4
          · intro hv
            by_cases h0 : (0 ∈ ids)
            · exact ⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl), t1, ids, hu, h0⟩
            · have : st.ntpv4 = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
                rcases hv with hv | hv
                · exact hv
                · exact absurd hv h0
              obtain ⟨x, hx, hx'⟩ := a5 this
              exact ⟨x, List.mem_append_left _ hx, hx'⟩
          · intro he; obtain ⟨x, hx, hx'⟩ := a7 he; exact ⟨x, List.mem_append_left _ hx, hx'⟩
          · intro x hx hcx
            rcases mem_append_singleton hx with hx | rfl
            · exact a8 x hx hcx
            · rw [t1]; rfl
    by_cases t4 : r.type = 4
    · simp only [validateLoop, ite_eq_right t0, ite_eq_right t1, ite_eq_left t4] at h
      split at h
      · contradiction
      · rename_i hs
        split at h
        · contradiction
        · rename_i ids hp
          refine hrec _ ?_ h
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hi
          have hn0 := count_zero_of' (by simpa using hs) a3 a4
          have hu : u16s r.body = some ids := by
            have := parseUint16s_eq r.body; rw [hp] at this; exact this.symm
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [countRec_append, ite_eq_right (by rw [t4]; decide), Nat.add_zero]; exact a1
          · rw [countRec_append, ite_eq_right (by rw [t4]; decide), Nat.add_zero]; exact a2
          · rw [countRec_append, ite_eq_left (show r.type = recAEAD from t4), hn0]
            exact ⟨fun _ => rfl, fun _ => rfl⟩
          · rw [countRec_append, ite_eq_left (show r.type = recAEAD from t4), hn0]
            exact Nat.le_refl _
          · intro h; obtain ⟨x, hx, hx'⟩ := a5 h; exact ⟨x, List.mem_append_left _ hx, hx'⟩
          · intro _; exact ⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl), t4, hu⟩
          · intro he; obtain ⟨x, hx, hx'⟩ := a7 he; exact ⟨x, List.mem_append_left _ hx, hx'⟩
          · intro x hx hcx
            rcases mem_append_singleton hx with hx | rfl
            · exact a8 x hx hcx
            · rw [t4]; rfl
    have n1 : r.type ≠ recNextProtocol := t1
    have n4 : r.type ≠ recAEAD := t4
    by_cases t5 : r.type = 1024
    · simp only [validateLoop, ite_eq_right t0, ite_eq_right t1, ite_eq_right t4, ite_eq_left t5] at h
      refine hrec _ ?_ h
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        keInv_skip hi n1 n4 (fun _ => by rw [t5]; rfl)
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    by_cases t6 : r.type = 2 ∨ r.type = 3 ∨ r.type = 5 ∨ r.type = 6 ∨ r.type = 7
    · simp only [validateLoop, ite_eq_right t0, ite_eq_right t1, ite_eq_right t4, ite_eq_right t5, ite_eq_left t6] at h
      refine hrec _ (keInv_skip hi n1 n4 (fun _ => ?_)) h
      unfold recognized
      rcases t6 with h' | h' | h' | h' | h' <;> rw [h'] <;> rfl
    · simp only [validateLoop, ite_eq_right t0, ite_eq_right t1, ite_eq_right t4, ite_eq_right t5, ite_eq_right t6] at h
      split at h
      · contradiction
      · rename_i hc
        refine hrec _ (keInv_skip hi n1 n4 (fun hc' => absurd hc' (by simpa using hc))) h

/-- `validateRequest` accepts only requests with exactly one Next Protocol record offering
NTPv4, exactly one AEAD record listing the chosen algorithm, an End of Message, and no
record with the Critical Bit set whose type it does not recognize; the chosen algorithm is
supported and has a key length. -/
theorem validateRequest_sound {sup : List Nat} {rs : List Record} {id : Nat} {c : Bool}
    (h : validateRequest sup rs = .ok (id, c)) :
    countRec recNextProtocol rs = 1 ∧
      (∃ r ∈ rs, r.type = recNextProtocol ∧ ∃ ids, u16s r.body = some ids ∧ 0 ∈ ids) ∧
      countRec recAEAD rs = 1 ∧
      (∃ r ∈ rs, r.type = recAEAD ∧ ∃ ids, u16s r.body = some ids ∧ id ∈ ids) ∧
      id ∈ sup ∧ (aeadIDToKeyLen id).isSome ∧ (∃ r ∈ rs, r.type = recEndOfMessage) ∧
      ∀ r ∈ rs, r.critical = true → recognized r.type = true := by
  unfold validateRequest at h
  split at h
  · contradiction
  · rename_i st hl
    have hi := validateLoop_inv rs KeState.init [] keInv_init st hl
    simp only [List.nil_append] at hi
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hi
    split at h
    · contradiction
    · rename_i he
      split at h
      · contradiction
      · rename_i hn
        split at h
        · contradiction
        · rename_i ha
          split at h
          · contradiction
          · split at h
            · rename_i id' hf
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have he' : st.sawEOM = true := by simpa using he
              have hn' : st.sawNextProto = true ∧ st.ntpv4 = true := by
                simp only [Bool.or_eq_true, Bool.not_eq_true'] at hn
                cases h1 : st.sawNextProto <;> cases h2 : st.ntpv4 <;> simp_all
              have ha' : st.sawAEAD = true := by simpa using ha
              have hmem := List.mem_of_find?_eq_some hf
              have hp := List.find?_some hf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
              obtain ⟨r4, hr4, ht4, hu4⟩ := a6 ha'
              exact ⟨a1.mp hn'.1, a5 hn'.2, a3.mp ha', ⟨r4, hr4, ht4, st.clientAEAD, hu4, hmem⟩,
                hp.1, hp.2, a7 he', a8⟩
            · contradiction

/-- §4.1.5 with the default `SupportedAEAD`: once the records pass the loop and the
mandatory checks, a client that offers AEAD_AES_SIV_CMAC_256 (15) gets an algorithm. -/
theorem validateRequest_mti {rs : List Record} {st : KeState}
    (hl : validateLoop rs KeState.init = .ok st) (he : st.sawEOM = true)
    (hn : st.sawNextProto = true) (h0 : st.ntpv4 = true) (ha : st.sawAEAD = true)
    (h15 : 15 ∈ st.clientAEAD) :
    ∃ id, validateRequest defaultSupportedAEAD rs = .ok (id, st.compliant) := by
  have hne : st.clientAEAD ≠ [] := fun h => by rw [h] at h15; cases h15
  have hsome : (st.clientAEAD.find? (fun id =>
      decide (id ∈ defaultSupportedAEAD) && (aeadIDToKeyLen id).isSome)).isSome := by
    rw [List.find?_isSome]
    exact ⟨15, h15, by decide⟩
  obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨id, ?_⟩
  unfold validateRequest
  rw [hl]
  simp only [he, hn, h0, ha, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by cases h : st.clientAEAD with
    | nil => exact absurd h hne
    | cons x xs => simp), hid]

/-- `r` with its Critical Bit set to `c` if it is an AEAD Algorithm Negotiation record,
unchanged otherwise. -/
def withAEADCritical (c : Bool) (r : Record) : Record :=
  if r.type = recAEAD then { r with critical := c } else r

/-- The loop reads an AEAD Algorithm Negotiation record the same way with or without the
Critical Bit. -/
theorem validateLoop_withAEADCritical (c : Bool) :
    ∀ (rs : List Record) (st : KeState),
      validateLoop (rs.map (withAEADCritical c)) st = validateLoop rs st := by
  intro rs
  induction rs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    by_cases t4 : r.type = 4
    · have hw : withAEADCritical c r = { r with critical := c } := ite_eq_left t4
      have t0 : r.type ≠ 0 := by rw [t4]; decide
      have t1 : r.type ≠ 1 := by rw [t4]; decide
      rw [List.map_cons, hw]
      simp only [validateLoop, ite_eq_right t0, ite_eq_right t1, ite_eq_left t4, ih]
    · have hw : withAEADCritical c r = r := ite_eq_right t4
      rw [List.map_cons, hw]
      simp only [validateLoop, ih]

/-- RFC 8915 §4.1.5: "The Critical Bit MAY be set." For every request, `validateRequest`
gives the same answer whether its AEAD Algorithm Negotiation records carry the Critical
Bit or not (server.go:272-281 never reads it). -/
theorem validateRequest_withAEADCritical (c : Bool) (sup : List Nat) (rs : List Record) :
    validateRequest sup (rs.map (withAEADCritical c)) = validateRequest sup rs := by
  unfold validateRequest
  rw [validateLoop_withAEADCritical]

/-- `buildResponse` opens with the critical Next Protocol record naming NTPv4 and the
AEAD record with the one chosen algorithm and no Critical Bit (§4.1.5: "The Critical Bit MAY
be set."), carries one New Cookie record per cookie, and ends with a critical, empty End of
Message (RFC 8915 §4.1.1, §4.1.2, §4.1.5, §4.1.6). -/
theorem buildResponse_shape (aead : Nat) (comp : Bool) (server : List UInt8) (port : Nat)
    (cookies : List (List UInt8)) :
    ∃ mid, buildResponse aead comp server port cookies =
      ⟨true, recNextProtocol, beBytes 2 0⟩ :: ⟨false, recAEAD, beBytes 2 aead⟩ ::
        (mid ++ cookies.map (fun c => ⟨false, recNewCookie, c⟩) ++ [⟨true, recEndOfMessage, []⟩]) ∧
      ∀ r ∈ mid, r.type = 1024 ∨ r.type = recServer ∨ r.type = recPort := by
  refine ⟨(if comp && decide (aead = 30) then [⟨false, 1024, []⟩] else []) ++
    (if server.isEmpty then [] else [⟨false, 6, server⟩]) ++
    (if port = 0 then [] else [⟨false, 7, beBytes 2 port⟩]), ?_, ?_⟩
  · simp only [buildResponse, List.cons_append, List.nil_append, List.append_assoc]; rfl
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · split at hr
      · rw [List.mem_singleton.mp hr]; exact Or.inl rfl
      · cases hr
    · split at hr
      · cases hr
      · rw [List.mem_singleton.mp hr]; exact Or.inr (Or.inl rfl)
    · split at hr
      · cases hr
      · rw [List.mem_singleton.mp hr]; exact Or.inr (Or.inr rfl)

/-- `exporterContext` is the §5.1 context for C2S (direction 0) and S2C (direction 1). -/
theorem exporterContext_eq (aead : Nat) :
    Go.exporterContext aead 0 = Spec.exporterContext aead false ∧
      Go.exporterContext aead 1 = Spec.exporterContext aead true := by
  simp [Go.exporterContext, Spec.exporterContext, beBytes]

/-- The effective cookie count is 1 to 32 (§4.1.6 asks for at least one). The handler loop
that seals that many cookies for `buildResponse` is not modeled. -/
theorem cookieCount_range (n : Nat) : 1 ≤ cookieCount n ∧ cookieCount n ≤ 32 := by
  unfold cookieCount
  by_cases h : n = 0
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have h' : 0 < n := Nat.pos_of_ne_zero h
    clear h
    exact ⟨by omega, by omega⟩

end Ntp.Relation
