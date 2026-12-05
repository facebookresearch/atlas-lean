/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 6716 §3 and Appendix B; RFC 7845 §3: Opus packets inside Ogg packets

`parseRegular` is the undelimited framing of RFC 6716 §3.2 with the well-formedness
rules [R1]–[R7] of §3.4. `parseSelfDelimited` is Appendix B. `parseMultistream` is the
RFC 7845 §3 packing of N Opus packets into one Ogg packet: the first N−1 self-delimited,
the last undelimited, all of the same duration. Durations are in 48 kHz samples, the
unit of the Ogg Opus granule position (RFC 7845 §4).
-/

namespace OggOpus

/-- RFC 6716 §3.1 Table 2: the frame size of a configuration, in 48 kHz samples
(2.5, 5, 10, 20, 40, 60 ms are 120, 240, 480, 960, 1920, 2880 samples). Defined for the
configurations 0…31 a TOC byte can carry; larger arguments have no meaning. -/
def frameSamples (config : Nat) : Nat :=
  if config < 12 then [480, 960, 1920, 2880].getD (config % 4) 0
  else if config < 16 then [480, 960].getD (config % 2) 0
  else [120, 240, 480, 960].getD (config % 4) 0

/-- The TOC byte's configuration number `config` (§3.1): its top five bits. -/
def tocConfig (toc : UInt8) : Nat := toc.toNat / 8
/-- The TOC byte's frame count code `c` (§3.1): its low two bits. -/
def tocCode (toc : UInt8) : Nat := toc.toNat % 4

/-- [R2]: no frame is longer than 1275 octets. -/
def maxFrameBytes : Nat := 1275

/-- [R5]: at most 120 ms of audio in a packet. -/
def maxPacketSamples : Nat := 5760

/-- §3.2.1 frame length coding: one octet below 252, otherwise `4 * second + first`. -/
def frameLength : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 252 then some (b.toNat, rest)
    else match rest with
      | [] => none
      | c :: rest' => some (4 * c.toNat + b.toNat, rest')

/-- §3.2.5 padding length: each 255 adds 254 padding octets and continues; a final value
0…254 adds itself. Returns the number of trailing padding octets and the rest. -/
def paddingLength : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat = 255 then (paddingLength rest).map fun pr => (pr.1 + 254, pr.2)
    else some (b.toNat, rest)

/-- `n` consecutive frame lengths (§3.2.5, VBR). -/
def frameLengths : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, r => some ([], r)
  | n + 1, r =>
    match frameLength r with
    | none => none
    | some (l, r') => (frameLengths n r').map fun pr => (l :: pr.1, pr.2)

/-- A parsed Opus packet: TOC, compressed frame lengths, and the padding octets. -/
structure OpusPacket where
  /-- The TOC byte. -/
  toc : UInt8
  /-- The compressed frame lengths in octets. -/
  frames : List Nat
  /-- The padding octets. -/
  padding : List UInt8
  deriving DecidableEq, Repr

/-- The packet duration in 48 kHz samples. -/
def OpusPacket.samples (p : OpusPacket) : Nat := p.frames.length * frameSamples (tocConfig p.toc)

/-- The code-3 frame count byte and padding length (§3.2.5): `(M, vbr, padding, rest)`,
or `none` for M = 0 or more than 120 ms [R5], or a truncated padding length. -/
def code3Header (toc fc : UInt8) (r : List UInt8) : Option (Nat × Bool × Nat × List UInt8) :=
  let m := fc.toNat % 64
  if m = 0 ∨ maxPacketSamples < m * frameSamples (tocConfig toc) then none
  else if fc.toNat / 64 % 2 = 1 then
    (paddingLength r).map fun pr => (m, decide (fc.toNat / 128 = 1), pr.1, pr.2)
  else some (m, decide (fc.toNat / 128 = 1), 0, r)

/-- Undelimited code-3 framing (§3.2.5, [R5]–[R7], [R2] for the implicit frame sizes). -/
def parseCode3 (toc : UInt8) : List UInt8 → Option OpusPacket
  | [] => none
  | fc :: r =>
    match code3Header toc fc r with
    | none => none
    | some (m, vbr, pad, r) =>
      if vbr then
        match frameLengths (m - 1) r with
        | none => none
        | some (ls, r) =>
          if ls.sum + pad ≤ r.length ∧ r.length - pad - ls.sum ≤ maxFrameBytes then
            some ⟨toc, ls ++ [r.length - pad - ls.sum], r.drop (r.length - pad)⟩
          else none
      else
        if pad ≤ r.length ∧ (r.length - pad) % m = 0 ∧ (r.length - pad) / m ≤ maxFrameBytes then
          some ⟨toc, List.replicate m ((r.length - pad) / m), r.drop (r.length - pad)⟩
        else none

/-- RFC 6716 §3.2 undelimited framing: the packet is all of `pkt`. -/
def parseRegular : List UInt8 → Option OpusPacket
  | [] => none
  | toc :: rest =>
    let n := rest.length
    match tocCode toc with
    | 0 => if n ≤ maxFrameBytes then some ⟨toc, [n], []⟩ else none
    | 1 => if n % 2 = 0 ∧ n / 2 ≤ maxFrameBytes then some ⟨toc, [n / 2, n / 2], []⟩ else none
    | 2 =>
      match frameLength rest with
      | none => none
      | some (n1, r) =>
        if n1 ≤ r.length ∧ r.length - n1 ≤ maxFrameBytes then some ⟨toc, [n1, r.length - n1], []⟩
        else none
    | _ => parseCode3 toc rest

/-- RFC 6716 Appendix B self-delimited framing: the packet and the octets after it. -/
def parseSelfDelimited : List UInt8 → Option (OpusPacket × List UInt8)
  | [] => none
  | toc :: rest =>
    match tocCode toc with
    | 0 =>
      match frameLength rest with
      | none => none
      | some (n1, r) => if n1 ≤ r.length then some (⟨toc, [n1], []⟩, r.drop n1) else none
    | 1 =>
      match frameLength rest with
      | none => none
      | some (n1, r) => if 2 * n1 ≤ r.length then some (⟨toc, [n1, n1], []⟩, r.drop (2 * n1)) else none
    | 2 =>
      match frameLength rest with
      | none => none
      | some (n1, r) =>
        match frameLength r with
        | none => none
        | some (n2, r) =>
          if n1 + n2 ≤ r.length then some (⟨toc, [n1, n2], []⟩, r.drop (n1 + n2)) else none
    | _ =>
      match rest with
      | [] => none
      | fc :: r =>
        match code3Header toc fc r with
        | none => none
        | some (m, vbr, pad, r) =>
          if vbr then
            match frameLengths (m - 1) r with
            | none => none
            | some (ls, r) =>
              match frameLength r with
              | none => none
              | some (nm, r) =>
                if ls.sum + nm + pad ≤ r.length then
                  some (⟨toc, ls ++ [nm], (r.drop (ls.sum + nm)).take pad⟩, r.drop (ls.sum + nm + pad))
                else none
          else
            match frameLength r with
            | none => none
            | some (n1, r) =>
              if m * n1 + pad ≤ r.length then
                some (⟨toc, List.replicate m n1, (r.drop (m * n1)).take pad⟩, r.drop (m * n1 + pad))
              else none

/-- RFC 7845 §3: an Ogg packet of `n` streams is `n − 1` self-delimited Opus packets
followed by one undelimited packet. -/
def parseMultistream : Nat → List UInt8 → Option (List OpusPacket)
  | 0, _ => none
  | 1, pkt => (parseRegular pkt).map fun p => [p]
  | n + 2, pkt =>
    match parseSelfDelimited pkt with
    | none => none
    | some (p, r) => (parseMultistream (n + 1) r).map fun ps => p :: ps

/-- Padding policy: RFC 6716 §3.2.5 obliges encoders to zero the padding octets and
decoders to accept any value. -/
inductive PaddingPolicy where
  | acceptAny
  | requireZero
  deriving DecidableEq, Repr

/-- Whether the policy admits the packet's padding octets. -/
def PaddingPolicy.admits (pol : PaddingPolicy) (p : OpusPacket) : Bool :=
  match pol with
  | .acceptAny => true
  | .requireZero => p.padding.all fun b => decide (b = 0)

/-- The verdict on one Ogg audio packet with `n` Opus streams: its duration when every
Opus packet is well formed, admitted by the padding policy, and of the duration of the
first (RFC 7845 §3, "SHOULD treat ... as if it were a malformed Opus packet"). -/
def audioPacketSamples (pol : PaddingPolicy) (n : Nat) (pkt : List UInt8) : Option Nat :=
  match parseMultistream n pkt with
  | none => none
  | some [] => none
  | some (p :: ps) =>
    if (p :: ps).all pol.admits ∧ ps.all (fun q => decide (q.samples = p.samples)) then
      some p.samples
    else none

end OggOpus
