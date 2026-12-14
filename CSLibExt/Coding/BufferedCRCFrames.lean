/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FixedLengthCRCFrames
public import CSLibExt.Coding.UnreflectedSerialCRC

@[expose] public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC
open FixedLengthCRCFrames (FrameToken)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- A parser emits a rejection or an acceptance carrying the complete payload. -/
inductive Output where
  | reject
  | accept (payload : List Bool)

/-- Idle, or an open frame with its bit count, CRC register, and accumulated body. -/
inductive State (r : ℕ) where
  | idle
  | inFrame (k : ℕ) (register : BitVec r) (body : List Bool)

/-- The fixed-length frame parser for `l` payload bits and `r` CRC bits with feedback taps
`taps`. It starts idle. From idle, `start` opens a frame with count `0`, a zero register and an
empty body, and any other token is rejected. In an open frame, `start` rejects and opens a fresh
frame; a bit is appended to the body, shifted into the register and counted while the count is
below `l + r`, and is rejected (returning to idle) otherwise; `endTok` accepts the first `l`
body bits when the count is `l + r` and the register is zero, and rejects otherwise, returning
to idle in both cases. An unfinished frame emits no final output. -/
def parser (r l : ℕ) (taps : BitVec r) :
    Cslib.Automata.SequentialTransducer (State r) FrameToken Output where
  step state token :=
    match state, token with
    | .idle, .start => (.inFrame 0 (0#r) [], [])
    | .idle, .bit _ => (.idle, [.reject])
    | .idle, .endTok => (.idle, [.reject])
    | .inFrame _ _ _, .start => (.inFrame 0 (0#r) [], [.reject])
    | .inFrame k register body, .bit b =>
        if k < l + r then
          (.inFrame (k + 1) (stepRegister r taps register b) (body ++ [b]), [])
        else
          (.idle, [.reject])
    | .inFrame k register body, .endTok =>
        if k = l + r ∧ register = 0#r then
          (.idle, [.accept (body.take l)])
        else
          (.idle, [.reject])
  start := .idle
  accept := Set.univ
  initOut := []
  finalOut := fun _ => []


open Cslib.Automata Polynomial

-- A length bound for reading an unpadded binary body as a polynomial, also when it is zero.
private lemma messagePoly_degree_lt (w : List Bool) : (messagePoly w).degree < w.length := by
  induction w with
  | nil => simp [messagePoly_nil]
  | cons b w ih =>
    rw [messagePoly_cons]; apply lt_of_le_of_lt (degree_add_le _ _) (max_lt _ _)
    · cases b with
      | false => simp [bitPoly]
      | true =>
        simp only [bitPoly, ite_true, one_mul, degree_X_pow]
        exact_mod_cast Nat.lt_succ_self _
    · exact ih.trans (by exact_mod_cast Nat.lt_succ_self w.length)

-- The transmitted MSB-first bits of the check register encode precisely its polynomial.
private lemma messagePoly_checkBits (r : ℕ) (taps : BitVec r) (w : List Bool) :
    messagePoly (FixedLengthCRCFrames.checkBits r taps w) =
      (finalRegister r taps w).toPolynomial := by
  let v := finalRegister r taps w
  let bits := Nat.toBitsBE r v.toNat
  have hd : (messagePoly bits).degree < taps.monicModulus.degree := by
    rw [degree_eq_natDegree (BitVec.monicModulus_monic taps).ne_zero, BitVec.monicModulus_natDegree]
    simpa [bits] using messagePoly_degree_lt bits
  have h := toPolynomial_runRegister r taps bits
  rw [(modByMonic_eq_self_iff (BitVec.monicModulus_monic taps)).2 hd] at h
  change messagePoly bits = v.toPolynomial
  exact h.symm.trans (congrArg BitVec.toPolynomial
    (FixedLengthCRCFrames.runRegister_toBitsBE r taps v))

-- Reading a bit suffix within the length limit emits nothing and preserves the entire body.
private theorem run_bits (r l : ℕ) (taps : BitVec r) (bits body : List Bool) (k : ℕ)
    (reg : BitVec r) (hk : k + bits.length ≤ l + r) :
    (parser r l taps).runFrom (.inFrame k reg body) (bits.map FrameToken.bit) =
      (.inFrame (k + bits.length) ((serialLFSR r taps).runState reg bits) (body ++ bits), []) := by
  induction bits generalizing body k reg with
  | nil => simp [SequentialTransducer.runFrom_nil, MealyMachine.runState, MealyMachine.runFrom]
  | cons b bs ih =>
    have hlt : k < l + r := by simp only [List.length_cons] at hk; omega
    have hb : k + 1 + bs.length ≤ l + r := by simp only [List.length_cons] at hk; omega
    rw [List.map_cons, SequentialTransducer.runFrom_cons]
    have hstep : (parser r l taps).step (.inFrame k reg body) (.bit b) =
        (.inFrame (k + 1) (stepRegister r taps reg b) (body ++ [b]), []) := by simp [parser, hlt]
    rw [hstep]; simp only [List.nil_append, Prod.mk.eta]
    simpa [MealyMachine.runState_cons, serialLFSR, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ih (body ++ [b]) (k + 1) (stepRegister r taps reg b) hb

-- The buffer and register just before any closing token, independent of the prior output.
theorem run_start_bits (r l : ℕ) (taps : BitVec r) (body : List Bool) (h : body.length ≤ l + r) :
    (parser r l taps).runFrom .idle (.start :: body.map FrameToken.bit) =
      (.inFrame body.length (runRegister r taps body) body, []) := by
  rw [SequentialTransducer.runFrom_cons]
  change (let z := (parser r l taps).runFrom (.inFrame 0 (0#r) []) (body.map FrameToken.bit);
    (z.1, [] ++ z.2)) = _
  rw [run_bits r l taps body [] 0 _ (by simpa using h)]; simp [runRegister, serialLFSR]


-- After a full body, the closing step validates the whole buffer before emitting a payload.
theorem run_complete_body (r l : ℕ) (taps : BitVec r) (body : List Bool)
    (hlen : body.length = l + r) :
    (parser r l taps).runFrom .idle ((.start :: body.map FrameToken.bit) ++ [.endTok]) =
      (.idle, if runRegister r taps body = 0#r then [.accept (body.take l)] else [.reject]) := by
  let S := parser r l taps
  have H := run_start_bits r l taps body hlen.le
  have hs : S.runState .idle (.start :: body.map FrameToken.bit) =
      .inFrame body.length (runRegister r taps body) body := congrArg Prod.fst H
  have ho : S.runOut .idle (.start :: body.map FrameToken.bit) = [] := congrArg Prod.snd H
  apply Prod.ext
  · change S.runState _ (_ ++ _) = _
    rw [SequentialTransducer.runState_append, hs, SequentialTransducer.runState_cons,
      SequentialTransducer.runState_nil]
    by_cases hz : runRegister r taps body = 0#r <;> simp [S, parser, hlen, hz]
  · change S.runOut _ (_ ++ _) = _
    rw [SequentialTransducer.runOut_append, hs, ho, SequentialTransducer.runOut_cons,
      SequentialTransducer.runOut_nil]
    by_cases hz : runRegister r taps body = 0#r <;> simp [S, parser, hlen, hz]

/-- **A fixed-length CRC frame parser recovers every encoded payload.** For a monic binary
generator $g$ of degree $r≥1$, a frame with an $l$-bit payload and its $r$ check bits has
a body of length $l+r$ whose polynomial is the systematic CRC encoding, divisible by $g$.
After the start and body, the parser has buffered every bit, its register is zero, and it has
emitted nothing. The end token returns it to idle and emits the original payload exactly once,
including leading zeros. Empty payloads are allowed. The generator degree is assumed positive,
as is implicit in Peterson and Davie, §2.4.2; the proof does not use this hypothesis.

Sources: ATLAS, "A fixed-length CRC frame parser recovers every encoded payload";
A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed., Pearson, 2011,
Chapter 3 (not read; unverified); W. W. Peterson and D. T. Brown, "Cyclic codes for error
detection", *Proceedings of the IRE* 49(1), 1961, pp. 228–235 (not read; unverified).

Source: L. L. Peterson and B. S. Davie, *Computer Networks: A Systems Approach*,
version 6.2-dev (consulted December 10, 2026), §2.4.2,
<https://book.systemsapproach.org/direct/error.html#cyclic-redundancy-check>, for the polynomial
encoding and the zero-remainder check; the framing convention and the parser are this file's. -/
theorem fixed_length_crc_frame_recovers_payload
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic)
    (hdegree : g.natDegree = r) (_hr : 1 ≤ r)
    (payload : List Bool) (hlength : payload.length = l) :
    let taps := g.toBitVec r
    let body := FixedLengthCRCFrames.encodedBody r taps payload
    body.length = l + r ∧
      messagePoly body = Cslib.CodingTheory.CRC.encode g (messagePoly payload) ∧
      g ∣ messagePoly body ∧
      runRegister r taps body = 0#r ∧
      (parser r l taps).runFrom .idle ([.start] ++ body.map FrameToken.bit) =
        (.inFrame (l + r) (0#r) body, []) ∧
      (parser r l taps).runFrom .idle (FixedLengthCRCFrames.encodeFrame r taps payload) =
        (.idle, [.accept payload]) := by
  dsimp only
  let taps := g.toBitVec r
  let body := FixedLengthCRCFrames.encodedBody r taps payload
  have hb : body.length = l + r := by simp [body, FixedLengthCRCFrames.encodedBody_length, hlength]
  have he : messagePoly body = Cslib.CodingTheory.CRC.encode g (messagePoly payload) := by
    rw [encode_eq_messagePoly_shift_add_finalRegister g r hg hdegree]
    change messagePoly (payload ++ FixedLengthCRCFrames.checkBits r taps payload) = _
    rw [messagePoly_append, messagePoly_checkBits]
    simp [FixedLengthCRCFrames.checkBits, taps]
  have hz := FixedLengthCRCFrames.runRegister_encodedBody_eq_zero r taps payload
  change runRegister r taps body = 0#r at hz
  refine ⟨hb, he, he ▸ Cslib.CodingTheory.CRC.dvd_encode _ _, hz, ?_, ?_⟩
  · simpa only [hb, hz, List.singleton_append] using run_start_bits r l taps body hb.le
  · change (parser r l taps).runFrom .idle ((.start :: body.map _) ++ [.endTok]) = _
    rw [run_complete_body r l taps body hb, ite_eq_left hz]
    rw [show body.take l = payload from List.take_left' hlength]

end CSLibExt.Coding.FixedLengthCRCFramesWanted
