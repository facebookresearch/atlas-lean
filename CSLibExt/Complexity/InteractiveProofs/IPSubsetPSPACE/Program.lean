/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Value

/-!
# The register program evaluating the optimal value

The register program that decides a language in `IP` from its verifier: it computes the coin
length $s$, the message cap $q$ and the number of rounds $r$ in unary by Horner's rule, evaluates
`optC` by a recursion over the rounds (procedure `OPT`) that enumerates messages and replies
(`ENM`, `ENA`) and, at the last round, the coin strings (`ENC`), checking each coin string for
consistency with the transcript by replaying the verifier's messages, and finally compares
`3 * optC` with `2 * 2 ^ s` in binary. Values are fixed-width binary numerals of width $s + 2$.

## Main definitions

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Reg`: the registers.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Pr`: the procedures.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.body`: the procedure bodies.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.mainC`: the main command.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-- **Registers of the IP program.** -/
inductive Reg
  | X | NN | S | CAP | RND | WID | ONE | K | T | T2 | E | W | WR | WR2 | O | MO | MC | EQ | OK
  | SV | M | A | DM | DA | SUM | MX | VAL | CNT | C | DC | G | V3 | TH | RES | Y1 | Y2 | Y3 | CY
  deriving DecidableEq

instance : Fintype Reg :=
  Fintype.ofList [.X, .NN, .S, .CAP, .RND, .WID, .ONE, .K, .T, .T2, .E, .W, .WR, .WR2, .O, .MO,
    .MC, .EQ, .OK, .SV, .M, .A, .DM, .DA, .SUM, .MX, .VAL, .CNT, .C, .DC, .G, .V3, .TH, .RES,
    .Y1, .Y2, .Y3, .CY] (by intro x; cases x <;> simp)

/-- **Procedures of the IP program.** `OPT` evaluates the value, `ENM` and `ENA` enumerate the
messages and the replies of a round, `ENC` the coin strings. -/
inductive Pr
  | OPT | ENM | ENA | ENC
  deriving DecidableEq

instance : Fintype Pr := Fintype.ofList [.OPT, .ENM, .ENA, .ENC] (by intro x; cases x <;> simp)

/-- Commands of the IP program; the oracle `true` is the message function, `false` the
decision function. -/
abbrev Cm := Cmd Reg Bool Pr

open Reg

/-- **Checking one message.** Pops the next message $m$ of the transcript into `MC`, asks the
message oracle on the current prefix and leaves in `EQ` whether the answer is $m$. -/
def consA : Cm :=
  popBlk T2 MC Y1 ;; cp WR WR2 Y1 ;; mv WR2 W ;; .call true W O ;; clr W ;; dec3 O MO ;;
  cp MC E Y1 ;; eqR MO E EQ

/-- **Recording the check.** Clears the flag `OK` when `EQ` holds `false`. -/
def consB : Cm := .ifh EQ .skip (neR OK) .skip ;; clr EQ

/-- **Extending the prefix.** Appends the message in `MC` and the next reply of the transcript to
the prefix, both in `WR` and in `T`. -/
def consC : Cm :=
  pushEnc MC WR Y1 ;; pushBlk MC T Y1 ;; popBlk T2 MC Y1 ;; pushEnc MC WR Y1 ;; pushBlk MC T Y1

/-- **One message of the consistency check.** Pops the next message $m$ of the transcript, asks
the message oracle on the current prefix, clears the flag `OK` unless the answer is $m$, and
extends the prefix by $m$ and by the following reply. -/
def consBody : Cm := consA ;; consB ;; consC

/-- **Preparing the consistency check.** Sets the flag `OK`, starts the encoded verifier input
in `WR` with the input and the coin string, and moves the transcript from `T` to `T2`, first
entry on top. -/
def visA : Cm :=
  .push OK true ;; mv X E ;; pushEnc E WR Y1 ;; mv E X ;; pushEnc C WR Y1 ;; moveBlocks T T2 E Y1

/-- **Asking the decision oracle.** Leaves the verifier's decision on the encoded input in `WR`
in `O`. -/
def visB : Cm := cp WR WR2 Y1 ;; mv WR2 W ;; .call false W O ;; clr W

/-- **Counting.** Increments `CNT` when both `OK` and `O` hold `true`, then clears the flags and
the encoded input. -/
def visD : Cm :=
  .ifh OK .skip .skip (.ifh O .skip .skip (addB CNT ONE CY Y1 Y2)) ;; clr O ;; clr OK ;; clr WR

/-- **Visiting a coin string.** Checks the consistency of the coin string in `C` with the
transcript, asks the decision oracle, and increments the counter `CNT` when both succeed. -/
def visitC : Cm := visA ;; .whl T2 true true consBody ;; visB ;; visD

/-- **The leaf of the recursion.** Counts the consistent accepting coin strings into `VAL`. -/
def leaf : Cm :=
  fill false WID CNT Y1 ;; cp S DC Y1 ;; .proc .ENC ;; clr DC ;; mvo CNT VAL Y1

/-- **Entering a reply, first half.** Extends the transcript by the current message and reply
and saves the sum and the maximum on `SV`. -/
def visA1a : Cm := cpBlk M T Y1 ;; cpBlk A T Y1 ;; pushBlk SUM SV Y1 ;; pushBlk MX SV Y1

/-- **Entering a reply, second half.** Saves the depths, the message and the reply on `SV`. -/
def visA1b : Cm := pushBlk DM SV Y1 ;; pushBlk DA SV Y1 ;; pushBlk M SV Y1 ;; pushBlk A SV Y1

/-- **Entering a reply.** Extends the transcript by the current message and reply and saves the
locals on `SV`. -/
def visA1 : Cm := visA1a ;; visA1b

/-- **Leaving a reply, first half.** Restores the reply, the message and the depths from `SV`. -/
def visA2a : Cm := popBlk SV A Y1 ;; popBlk SV M Y1 ;; popBlk SV DA Y1 ;; popBlk SV DM Y1

/-- **Leaving a reply, second half.** Restores the maximum and the sum from `SV` and drops the
current message and reply from the transcript. -/
def visA2b : Cm := popBlk SV MX Y1 ;; popBlk SV SUM Y1 ;; dropBlk T ;; dropBlk T

/-- **Leaving a reply.** Restores the locals from `SV` and drops the current message and reply
from the transcript. -/
def visA2 : Cm := visA2a ;; visA2b

/-- **Visiting a reply.** Extends the transcript by the current message and reply, saves the
locals, evaluates the remaining rounds, restores the locals and updates the maximum `MX`. -/
def visitA : Cm := visA1 ;; .proc .OPT ;; visA2 ;; maxB MX VAL G Y1 Y2 Y3 ;; clr VAL

/-- **Visiting a message.** Adds the maximum over the replies to the sum `SUM`. -/
def visitM : Cm :=
  fill false WID MX Y1 ;; cp CAP DA Y1 ;; .proc .ENA ;; clr DA ;; addB SUM MX CY Y1 Y2 ;; clr MX

/-- **A round.** Sums over the messages into `VAL`. -/
def optK : Cm :=
  .pop K ;; fill false WID SUM Y1 ;; cp CAP DM Y1 ;; .proc .ENM ;; clr DM ;; mvo SUM VAL Y1 ;;
    .push K true

/-- **Branching of an enumeration.** Extends the string in `r` by `false` and by `true`, running
procedure `p` on both, with `d` the remaining depth. -/
def branch (r d : Reg) (p : Pr) : Cm :=
  .pop d ;; .push r false ;; .proc p ;; .pop r ;; .push r true ;; .proc p ;; .pop r ;; .push d true

/-- **Procedure bodies of the IP program.** -/
def body : Pr → Cm
  | .OPT => .ifh K leaf optK optK
  | .ENM => visitM ;; .ifh DM .skip (branch M DM .ENM) (branch M DM .ENM)
  | .ENA => visitA ;; .ifh DA .skip (branch A DA .ENA) (branch A DA .ENA)
  | .ENC => .ifh DC visitC (branch C DC .ENC) (branch C DC .ENC)

/-- **Computing the parameters.** The input length and the values of the polynomials with
coefficient lists `cs`, `cq` and `cr` (highest degree first) at it, in unary. -/
def main1 (cs cq cr : List ℕ) : Cm :=
  fill true X NN Y1 ;; hornerC NN S Y1 Y2 cs ;; hornerC NN CAP Y1 Y2 cq ;; hornerC NN RND Y1 Y2 cr

/-- **Preparing the recursion.** The width $s + 2$ in unary, the numeral $1$ of that width, and
the number of rounds in `K`. -/
def main2 : Cm :=
  cp S WID Y1 ;; .push WID true ;; .push WID true ;; fill false S ONE Y1 ;; .push ONE false ;;
  .push ONE true ;; cp RND K Y1

/-- **Tripling the value.** -/
def main3 : Cm := cp VAL V3 Y1 ;; addB V3 VAL CY Y1 Y2 ;; addB V3 VAL CY Y1 Y2

/-- **The final comparison.** Writes the numeral $2^{s+1}$ into `TH` and leaves in `RES` the bit
$3 \cdot \mathrm{VAL} \ge 2^{s+1}$. -/
def main4 : Cm :=
  .push TH true ;; fill false S TH Y1 ;; .push TH false ;; geB V3 TH RES Y1 Y2 Y3

/-- **Main command of the IP program.** For polynomials $s$, $q$ and $r$ (as coefficient lists
`cs`, `cq` and `cr`, highest degree first), computes $s$, $q$ and $r$ in unary, the width
$s + 2$, the numeral $1$, runs `OPT` on $r$ rounds, and leaves in `RES` the bit
$3 \cdot \mathrm{VAL} \ge 2^{s+1}$. -/
def mainC (cs cq cr : List ℕ) : Cm := main1 cs cq cr ;; main2 ;; .proc .OPT ;; main3 ;; main4

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
