/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.InformationTheory.FixedLengthCRCFramesWanted
public import CSLibExt.Coding.SerialCRCBurstDetection

@[expose] public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC
open FixedLengthCRCFrames (FrameToken)
open SerialCRCBurstDetection (IsBitBurstLE)

/-- **The CRC frame parser rejects every frame hit by a short burst.**
For a monic binary generator of degree `r ≥ 1` with constant coefficient one,
encode an MSB-first payload of exactly `l` bits, including leading zeros, and
XOR its body with an equally long nonzero nonwrapping burst of length at most `r`.
Keeping Start and End unchanged, the parser run from Idle emits exactly one
rejection, returns to Idle, and emits no acceptance carrying any payload.
Both the encoded and corrupted bodies have `l + r` bits. Before End, the parser
has counted and buffered all those bits and emitted nothing; its register is the
corrupted body polynomial modulo the generator, and both register and remainder
are nonzero.

Sources: A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed.,
Pearson, 2011, Chapter 3; W. W. Peterson and D. T. Brown, "Cyclic codes for
error detection", *Proceedings of the IRE* 49(1), 1961, pp. 228–235. -/
theorem_wanted fixed_length_crc_frame_rejects_burst
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic)
    (hdegree : g.natDegree = r) (hr : 1 ≤ r) (hg0 : g.eval 0 = 1)
    (payload : List Bool) (hlength : payload.length = l)
    (e : List Bool) (heLength : e.length = l + r)
    (L : ℕ) (hburst : IsBitBurstLE e L) (hL : L ≤ r) :
    let taps := g.toBitVec r
    let body := FixedLengthCRCFrames.encodedBody r taps payload
    let corrupted := List.zipWith Bool.xor body e
    let register := runRegister r taps corrupted
    let frame := [FrameToken.start] ++ corrupted.map FrameToken.bit ++ [FrameToken.endTok]
    body.length = l + r ∧
      corrupted.length = l + r ∧
      register.toPolynomial = messagePoly corrupted %ₘ g ∧
      messagePoly corrupted %ₘ g ≠ 0 ∧
      register ≠ 0#r ∧
      (parser r l taps).runFrom .idle ([.start] ++ corrupted.map FrameToken.bit) =
        (.inFrame (l + r) register corrupted, []) ∧
      (parser r l taps).runFrom .idle frame = (.idle, [.reject]) ∧
      ∀ acceptedPayload : List Bool,
        Output.accept acceptedPayload ∉ (parser r l taps).runOut .idle frame

end CSLibExt.Coding.FixedLengthCRCFramesWanted
