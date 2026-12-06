/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.UnreflectedSerialCRC

@[expose] public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Frame delimiters and binary body tokens; `endFrame` denotes End. -/
inductive Token where
  | start
  | bit (b : Bool)
  | endFrame

/-- A parser emits a rejection or an acceptance carrying the complete payload. -/
inductive Output where
  | reject
  | accept (payload : List Bool)

/-- Idle, or an open frame with its bit count, CRC register, and accumulated body. -/
inductive State (r : ℕ) where
  | idle
  | inFrame (k : ℕ) (register : BitVec r) (body : List Bool)

/-- The fixed-length frame parser. An unfinished frame emits no final output. -/
def parser (r l : ℕ) (taps : BitVec r) :
    Cslib.Automata.SequentialTransducer (State r) Token Output where
  step state token :=
    match state, token with
    | .idle, .start => (.inFrame 0 (0#r) [], [])
    | .idle, .bit _ => (.idle, [.reject])
    | .idle, .endFrame => (.idle, [.reject])
    | .inFrame _ _ _, .start => (.inFrame 0 (0#r) [], [.reject])
    | .inFrame k register body, .bit b =>
        if k < l + r then
          (.inFrame (k + 1) (stepRegister r taps register b) (body ++ [b]), [])
        else
          (.idle, [.reject])
    | .inFrame k register body, .endFrame =>
        if k = l + r ∧ register = 0#r then
          (.idle, [.accept (body.take l)])
        else
          (.idle, [.reject])
  start := .idle
  accept := Set.univ
  initOut := []
  finalOut := fun _ => []

/-- Exactly `r` CRC check bits, most significant bit first. -/
def checkBits (r : ℕ) (taps : BitVec r) (payload : List Bool) : List Bool :=
  (finalRegister r taps payload).toBoolListLE.reverse

/-- The payload followed by its fixed-width CRC check bits. -/
def encodedBody (r : ℕ) (taps : BitVec r) (payload : List Bool) : List Bool :=
  payload ++ checkBits r taps payload

/-- Start, the encoded body in transmission order, and End. -/
def encodedFrame (r : ℕ) (taps : BitVec r) (payload : List Bool) : List Token :=
  [.start] ++ (encodedBody r taps payload).map Token.bit ++ [.endFrame]

/-- **A fixed-length CRC frame parser recovers every encoded payload.**
For any monic binary generator of degree `r ≥ 1` and any payload of length `l`,
including leading zeros and the empty payload, the encoded frame emits exactly
one acceptance carrying that payload and returns to Idle. Its body has `l + r`
bits, represents the polynomial CRC encoding, and is divisible by the generator.
Before End, the parser has buffered the entire body, its register is zero, and
it has emitted nothing. The register interpretation is supplied by
`UnreflectedSerialCRC.toPolynomial_runRegister`.

Sources: ATLAS, "A fixed-length CRC frame parser recovers every encoded payload";
A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed., Pearson, 2011,
Chapter 3; W. W. Peterson and D. T. Brown, "Cyclic codes for error detection",
*Proceedings of the IRE* 49(1), 1961, pp. 228–235. -/
theorem_wanted fixed_length_crc_frame_recovers_payload
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic)
    (hdegree : g.natDegree = r) (hr : 1 ≤ r)
    (payload : List Bool) (hlength : payload.length = l) :
    let taps := g.toBitVec r
    let body := encodedBody r taps payload
    body.length = l + r ∧
      messagePoly body = Cslib.CodingTheory.CRC.encode g (messagePoly payload) ∧
      g ∣ messagePoly body ∧
      runRegister r taps body = 0#r ∧
      (parser r l taps).runFrom .idle ([.start] ++ body.map Token.bit) =
        (.inFrame (l + r) (0#r) body, []) ∧
      (parser r l taps).runFrom .idle (encodedFrame r taps payload) =
        (.idle, [.accept payload])

end CSLibExt.Coding.FixedLengthCRCFramesWanted
