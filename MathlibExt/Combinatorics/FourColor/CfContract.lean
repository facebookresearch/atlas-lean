/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcontract.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfMap

/-!
# Configuration contracts

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcontract.v`).

A configuration's contract annotation lists indices into a transversal of the kernel edges of the
configuration map (the edges not on the ring), enumerated in the reverse order in which they
become kernel edges during the construction: each `Y` step but the initial one adds its foot,
each `H` step adds its crossbar, left foot and right foot. This file holds the computational
side: the contract mask, the contracted construction program `cfctr` (whose ring colourings are
the contract colourings), and the validity test of the contract (sparse, size between 1 and 4,
with a triad when of size 4).

## Main definitions

* `MetaMathlibExt.FourColor.ctrmsize`: the number of kernel edges of a configuration map.
* `MetaMathlibExt.FourColor.ctrmask`, `MetaMathlibExt.FourColor.cfcontractMask`: contract masks.
* `MetaMathlibExt.FourColor.cfctr`: the contracted program.
* `MetaMathlibExt.FourColor.ctrband`, `MetaMathlibExt.FourColor.cptriad`,
  `MetaMathlibExt.FourColor.validCtrm`: the contract validity test.
* `MetaMathlibExt.FourColor.contractProg`: the contracted program of a valid contract.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Boolean masks** (mathcomp's `mask`): `bmask m s` keeps the entries of `s` at the positions
where `m` is `true`: `bmask (b :: m) (x :: s) = if b then x :: bmask m s else bmask m s`, and
`bmask m s = []` when either list is empty. -/
def bmask {α : Type*} : List Bool → List α → List α
  | b :: m, x :: s => if b then x :: bmask m s else bmask m s
  | _, _ => []

/-- **Number of kernel edges** (Gonthier's `ctrmsize`): `0` for the initial `Y`, `1` more for
each other `Y` step, `3` more for each `H` step, and rotations add nothing. -/
def ctrmsize : Cprog → ℕ
  | .r _ :: cp => ctrmsize cp
  | [.y] => 0
  | .y :: cp => ctrmsize cp + 1
  | .h :: cp => ctrmsize cp + 3
  | _ => 0

/-- Gonthier's `ctrmask_rec`: `ctrmaskRec cci i n = [i ∈ cci, i + 1 ∈ cci, …, i + n - 1 ∈ cci]`. -/
def ctrmaskRec (cci : List ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, n + 1 => decide (i ∈ cci) :: ctrmaskRec cci (i + 1) n

/-- **Contract masks** (Gonthier's `ctrmask`): the mask of the kernel edges whose index is in
`cci`, `ctrmaskRec cci 0 (ctrmsize cp)`. -/
def ctrmask (cp : Cprog) (cci : List ℕ) : List Bool := ctrmaskRec cci 0 (ctrmsize cp)

/-- **The contract mask of a configuration** (Gonthier's `cfcontract_mask`):
`ctrmask cf.prog cf.contractRef`. -/
def cfcontractMask (cf : Config) : List Bool := ctrmask cf.prog cf.contractRef

/-- Gonthier's `nsp`: `nsp b₁ b₂ b₃ = if b₁ then b₂ || b₃ else b₂ && b₃`, true when an edge
selected by `b₁` would make the contract not sparse at a node with edges `b₁, b₂, b₃`, or when
an unselected `b₁` sits between two selected edges. -/
def nsp (b₁ b₂ b₃ : Bool) : Bool := if b₁ then b₂ || b₃ else b₂ && b₃

/-- **The contracted program** (Gonthier's `cfctr`): for the contract erasing the ring edges
selected by `mr` and the kernel edges selected by `mc` of the configuration program `cp`,
`cfctr mr mc cp` is `none` when one of its local sparseness tests fails, and otherwise
`some cpc`, where `cpc` is a construction program (with `U`, `K` and `A` steps) of the
contracted map; the defining equations are those of Gonthier's `cfctr`, one per step kind. -/
def cfctr : List Bool → List Bool → Cprog → Option Cprog
  | mr, mc, .r i :: cp =>
    let mr' := rotr i mr
    (cfctr mr' mc cp).map fun cpc => .r ((mr'.take i).countP (!·)) :: cpc
  | b₁ :: b₂ :: b₃ :: _, _, [.y] =>
    if nsp b₁ b₂ b₃ then none else some (if b₁ || b₂ || b₃ then [] else [.y])
  | b₁ :: b₂ :: mr, b₃ :: mc, .y :: cp =>
    if nsp b₁ b₂ b₃ then none else
    (cfctr (b₃ :: mr) mc cp).map fun cpc =>
      if b₁ || b₂ then cpc else (if b₃ then .u else .y) :: cpc
  | b₁ :: b₂ :: mr, b₃ :: b₄ :: b₅ :: mc, .h :: cp =>
    if nsp b₃ b₁ b₄ || nsp b₃ b₂ b₅ then none else
    if b₁ && b₂ && mr.all id then none else
    (cfctr (b₄ :: b₅ :: mr) mc cp).map fun cpc =>
      if b₃ then cpc else
      if b₁ then (if b₂ then .a :: cpc else if b₅ then cpc else .k :: cpc)
      else if b₂ then (if b₄ then cpc else .k :: cpc)
      else if b₄ then (if b₅ then .u :: cpc else .y :: cpc)
      else if b₅ then .y :: cpc else .h :: cpc
  | _, _, _ => none

/-- **Contract bands** (Gonthier's `ctrband`): for a contract mask `cm` of the kernel edges of
`cp`, the face mask selecting the faces of `cpmap cp` incident to a contract edge; the defining
equations are those of Gonthier's `ctrband`, one per step kind. -/
def ctrband : List Bool → Cprog → Cfmask
  | cm, .r n :: cp =>
    let cb := ctrband cm cp
    ⟨rot n cb.ring, cb.kernel⟩
  | _, [.y] => ⟨List.replicate 3 false, []⟩
  | b₁ :: cm, .y :: cp =>
    match ctrband cm cp with
    | ⟨a₀ :: a₁ :: mr, mk⟩ => ⟨(b₁ || a₀) :: false :: (b₁ || a₁) :: mr, mk⟩
    | _ => ⟨[], []⟩
  | b₁ :: b₀ :: b₂ :: cm, .h :: cp =>
    match ctrband cm cp with
    | ⟨a₀ :: a₁ :: a₂ :: mr, mk⟩ =>
      ⟨(b₀ || a₀) :: b₁ :: (b₂ || a₂) :: mr, (b₀ || b₁ || b₂ || a₁) :: mk⟩
    | _ => ⟨[], []⟩
  | _, _ => ⟨[], []⟩

/-- **Triads** (Gonthier's `cptriad`): `cptriad ccm cp i` holds if some kernel face of `cpmap cp`
with index below `i` is adjacent to at least three of the faces selected by `ccm` and not adjacent
to some face selected by `ccm`. -/
def cptriad (ccm : Cfmask) (cp : Cprog) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    let t := cpadj (cfmask1 cp i) cp
    let mct := bmask ccm.ring t.ring ++ bmask ccm.kernel t.kernel
    if mct.any (!·) && decide (2 < mct.count true) then true else cptriad ccm cp i

/-- **Valid contract masks** (Gonthier's `valid_ctrm`): a contract mask selecting `n` edges is
valid if `1 ≤ n ≤ 3`, or `n = 4` and the kernel has a triad for the contract band. -/
def validCtrm (cm : List Bool) (cp : Cprog) : Bool :=
  let n := cm.count true
  if n = 4 then cptriad (ctrband cm cp) cp (cpksize cp) else 0 < n && n ≤ 3

/-- **The contracted program of a configuration** (the program part of Gonthier's
`contract_ctree`): `some cpc` when `cfctr` succeeds on the contract mask of `cf` with no ring
edge selected and the contract mask is valid, `none` otherwise. -/
def contractProg (cf : Config) : Option Cprog :=
  let cp := cf.prog
  let cm := cfcontractMask cf
  match cfctr (List.replicate (cprsize cp) false) cm cp with
  | some cpc => if validCtrm cm cp then some cpc else none
  | none => none

end MetaMathlibExt.FourColor
