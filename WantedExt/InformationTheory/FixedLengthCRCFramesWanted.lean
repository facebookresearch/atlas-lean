/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.BufferedCRCFrames

@[expose] public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC
open FixedLengthCRCFrames (FrameToken)

/-- **The CRC frame parser accepts exactly the well-formed frames.**
Let `g` be a monic binary polynomial of degree `r ≥ 1`, with feedback taps `g.toBitVec r`, and
run `parser r l` from `State.idle` on a finite token list `ts`. Call the `l + r + 2` consecutive
tokens starting at position `i` a well-formed frame when they are `start`, then `bit w₀`, …,
`bit w_{l+r-1}`, then `endTok`, and `g` divides the body polynomial `messagePoly w`, that is
`∑ j, w_j X^(l+r-1-j)`. Then:

1. the payloads of the outputs `accept p`, in order, are exactly `w.take l` for the well-formed
   frames of `ts`, in the order of their positions: the parser accepts each well-formed frame
   exactly once and accepts nothing else;
2. outside a frame, in `State.idle`, a `bit` or an `endTok` outputs `reject`;
3. starting from `State.idle`, an `endTok` after `start` and fewer than `l + r` body bits, or a
   body bit after `start` and `l + r` of them, outputs `reject` and returns to `State.idle`;
4. a `start` inside a frame, after `start` and at most `l + r` body bits, outputs `reject` and
   opens a new candidate frame with count `0`, zero register and empty body;
5. a frame still open at the end of the input, a `start` followed by at most `l + r` body bits,
   adds no accepted payload to those of the tokens before it.

Source: ATLAS, “The CRC frame parser accepts exactly the well-formed frames”, for the
statement, with `parser` as the construction; L. L. Peterson and B. S. Davie, *Computer
Networks: A Systems Approach*, version 6.2-dev (consulted December 14, 2026), §2.4.2,
<https://book.systemsapproach.org/direct/error.html#cyclic-redundancy-check>, for the
polynomial of a message, most significant bit first, and the zero-remainder check. The framing
convention and the parser are those of `parser`. -/
public theorem_wanted crc_frame_parser_accepts_exactly_well_formed_frames
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic) (hdegree : g.natDegree = r)
    (hr : 1 ≤ r) :
    let P := parser r l (g.toBitVec r)
    let accepted := fun os : List Output =>
      os.filterMap fun o => match o with
        | Output.accept p => some p
        | Output.reject => none
    let window := fun (ts : List FrameToken) (i : ℕ) => (ts.drop i).take (l + r + 2)
    let body := fun (ts : List FrameToken) (i : ℕ) =>
      (window ts i).filterMap fun t => match t with
        | FrameToken.bit b => some b
        | _ => none
    let WellFormed := fun (ts : List FrameToken) (i : ℕ) =>
      (body ts i).length = l + r ∧
        window ts i =
          FrameToken.start :: (body ts i).map FrameToken.bit ++ [FrameToken.endTok] ∧
        g ∣ messagePoly (body ts i)
    (∀ ts : List FrameToken,
      accepted (P.runOut State.idle ts) =
        ((List.range ts.length).filter fun i =>
          @decide (WellFormed ts i) (Classical.propDecidable _)).map
            fun i => (body ts i).take l) ∧
    (∀ b : Bool, P.step State.idle (FrameToken.bit b) = (State.idle, [Output.reject])) ∧
    P.step State.idle FrameToken.endTok = (State.idle, [Output.reject]) ∧
    (∀ w : List Bool, w.length < l + r →
      P.runFrom State.idle (FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok]) =
        (State.idle, [Output.reject])) ∧
    (∀ (w : List Bool) (b : Bool), w.length = l + r →
      P.runFrom State.idle (FrameToken.start :: (w ++ [b]).map FrameToken.bit) =
        (State.idle, [Output.reject])) ∧
    (∀ w : List Bool, w.length ≤ l + r →
      P.runFrom State.idle (FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.start]) =
        (State.inFrame 0 (0#r) [], [Output.reject])) ∧
    (∀ (ts : List FrameToken) (w : List Bool), w.length ≤ l + r →
      accepted (P.runOut State.idle (ts ++ FrameToken.start :: w.map FrameToken.bit)) =
        accepted (P.runOut State.idle ts))

end CSLibExt.Coding.FixedLengthCRCFramesWanted
