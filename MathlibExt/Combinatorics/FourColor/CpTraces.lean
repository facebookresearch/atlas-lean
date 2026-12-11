/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcolor.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfMap
public import MathlibExt.Combinatorics.FourColor.Color

/-!
# Ring traces of construction steps

The trace transformer of a construction step and the trace set of a construction program: the
meaning, on full ring traces, of G. Gonthier's `cpcolor1` and `cpcolor` (math-comp/fourcolor,
file `cfcolor.v`).

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcolor.v`).

## Main definitions

* `MetaMathlibExt.FourColor.cpcolor1Step`: the traces produced by one step from one trace.
* `MetaMathlibExt.FourColor.cpcolor1Set`, `MetaMathlibExt.FourColor.progTraces`: on sets.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-- **Traces produced by one construction step** (the trace part of Gonthier's `cpcolor1`), from
a full ring trace `et` of the map before the step: `r n` gives `rot n et`; `r'` gives `rotr 1 et`
when `et` has at least two edges; `u` gives `[c, c] ++ et` for every `c ∈ {c1, c2, c3}`; `k` gives
`(e₁ + e₂) :: et'` from `e₁ :: e₂ :: et'` when `e₁ ≠ e₂`; `y` gives `[e231 e₁, e312 e₁] ++ et'` and
`[e312 e₁, e231 e₁] ++ et'` from `e₁ :: et'`; `h` gives `[c, c] ++ et'` for `c ∈ {e231 e₁, e312 e₁}`
from `e₁ :: e₁ :: et'`, and `[e₂, e₁] ++ et'` from `e₁ :: e₂ :: et'` with `e₁ ≠ e₂`; `a` gives `et'`
(or `[e₁, e₁]` when `et'` is empty) from `e₁ :: e₁ :: et'`; nothing otherwise. -/
def cpcolor1Step : CpStep → Colseq → List Colseq
  | .r n, et => [rot n et]
  | .r', et => if et.length ≤ 1 then [] else [rotr 1 et]
  | .u, et => [c1 :: c1 :: et, c2 :: c2 :: et, c3 :: c3 :: et]
  | .k, e₁ :: e₂ :: et => if e₁ = e₂ then [] else [(e₁ + e₂) :: et]
  | .y, e₁ :: et => [e231 e₁ :: e312 e₁ :: et, e312 e₁ :: e231 e₁ :: et]
  | .h, e₁ :: e₂ :: et =>
    if e₁ = e₂ then [e231 e₁ :: e231 e₁ :: et, e312 e₁ :: e312 e₁ :: et] else [e₂ :: e₁ :: et]
  | .a, e₁ :: e₂ :: et => if e₁ = e₂ then [if et = [] then [e₁, e₂] else et] else []
  | _, _ => []

/-- **Trace sets after a step**: `cpcolor1Set s T = {et' | ∃ et ∈ T, et' ∈ cpcolor1Step s et}`. -/
def cpcolor1Set (s : CpStep) (T : Set Colseq) : Set Colseq :=
  {et' | ∃ et ∈ T, et' ∈ cpcolor1Step s et}

/-- **The traces of the base map** (`cpmap0`): `[c, c]` for `c ∈ {c1, c2, c3}`. -/
def baseTraces : Set Colseq := {[c1, c1], [c2, c2], [c3, c3]}

/-- **The trace set of a program**: the steps of `cp` applied right to left to `baseTraces`,
`progTraces cp = cp.foldr cpcolor1Set baseTraces`. -/
def progTraces (cp : Cprog) : Set Colseq := cp.foldr cpcolor1Set baseTraces

end MetaMathlibExt.FourColor
