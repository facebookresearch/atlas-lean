/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.KempeTree
import MathlibExt.Combinatorics.FourColor.CfColor

/-! # Kernel evaluation of the colour and chromogram tree machinery

The Birkhoff checks for rings of size at most `6` evaluate the initial trees, `ctreePickRev`,
`ctreeOfTtail`, `kempeTreeClosure` and `cpcolor` in the kernel. These checks run each of them with
`decide +kernel` on the shapes those checks use. -/

namespace MetaMathlibExt.FourColor

open Color

/-- One Birkhoff-style closure step for ring size `h`: pick a trace common to the initial tree and
its reversal, remove its Kempe closure from the initial trees, and report whether no chromogram
was matched, the number of remaining traces, and whether the remaining chromogram tree is
empty. -/
def closureStep (h : ℕ) : Bool × ℕ × Bool :=
  let ctu := ctreeInitTree h
  let gtu := gtreeInitTree h
  match ctreePickRev ctu ctu with
  | e :: et =>
    let r := kempeTreeClosure (h - 1) h ctu (ctreeOfTtail (etrace (belast e et))) gtu
    (gtreeEmpty r.2.fst, ctreeSize r.1, gtreeEmpty r.2.snd)
  | [] => (false, 0, false)

/-- Two successive closure steps for ring size `h`, the second one restarting from the result of
the first with the trace picked again from the remaining tree. -/
def closureStep2 (h : ℕ) : ℕ :=
  let ctu := ctreeInitTree h
  let gtu := gtreeInitTree h
  match ctreePickRev ctu ctu with
  | e :: et =>
    let r := kempeTreeClosure (h - 1) h ctu (ctreeOfTtail (etrace (belast e et))) gtu
    match ctreePickRev r.1 r.1 with
    | e' :: et' =>
      let r' := kempeTreeClosure (h - 1) h r.1 (ctreeOfTtail (etrace (belast e' et'))) r.2.snd
      ctreeSize r'.1
    | [] => 0
  | [] => 0

example : ctreeSize (ctreeInitTree 2) = 3 := by decide +kernel
example : ctreeSize (ctreeInitTree 3) = 12 := by decide +kernel
example : ctreeSize (ctreeInitTree 4) = 30 := by decide +kernel
example : ctreeSize (ctreeInitTree 5) = 93 := by decide +kernel
example : ctreeSize (ctreeInitTree 6) = 273 := by decide +kernel

example : gtreeMem (gtreeInitTree 6) [.gpush, .gskip, .gpush, .gpop1, .gpop0, .gskip] = true := by
  decide +kernel

example : ctreePickRev (ctreeInitTree 5) (ctreeInitTree 5) = [c1, c1, c1, c1, c1, c1] := by
  decide +kernel

example : closureStep 2 = (true, 0, true) := by decide +kernel
example : closureStep 3 = (true, 9, false) := by decide +kernel
example : closureStep 4 = (true, 27, false) := by decide +kernel
example : closureStep 5 = (true, 90, false) := by decide +kernel
example : closureStep 6 = (true, 270, false) := by decide +kernel

example : closureStep2 5 = 87 := by decide +kernel
example : closureStep2 6 = 267 := by decide +kernel

/-- The closure of the whole initial colour tree for ring size `h`, which removes every
chromogram. -/
def fullClosureSize (h : ℕ) : ℕ :=
  let ctu := ctreeInitTree h
  ctreeSize (kempeTreeClosure (h - 1) h ctu ctu (gtreeInitTree h)).1

example : fullClosureSize 5 = 0 := by decide +kernel
example : fullClosureSize 6 = 0 := by decide +kernel

example : ctreeSize (cpcolor []) = 3 := by decide +kernel
example : ctreeSize (cpcolor [.u, .y]) = 9 := by decide +kernel
example : ctreeSize (cpcolor [.h, .r 4, .y, .y, .y]) = 15 := by decide +kernel
example : ctreeDisjoint (ctreeInitTree 4) (cpcolor [.u, .y]) = false := by decide +kernel
example : ctreeSize (kempeTree [.h, .r 4, .y, .y, .y]) = 15 := by decide +kernel

end MetaMathlibExt.FourColor
