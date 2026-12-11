/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Kempe
public import MathlibExt.Combinatorics.FourColor.Reducibility.Net13
public import MathlibExt.Combinatorics.FourColor.Reducibility.Net14
public meta import Lean.Elab.Term

/-!
# The reducibility check of a configuration

`checkConfig cf` runs the contract validity test, computes the base-3 trace sets of the
colourings of the configuration map and of the contracted map, and runs the bit-parallel Kempe
closure loop with the conversion network for the configuration's ring size.

## Main definitions

* `MetaMathlibExt.FourColor.netFor`: the conversion network for a ring size.
* `MetaMathlibExt.FourColor.checkConfig`: the reducibility check.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 6. -/
def net6 : List (ℕ × ℕ) := conv_net% 6
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 7. -/
def net7 : List (ℕ × ℕ) := conv_net% 7
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 8. -/
def net8 : List (ℕ × ℕ) := conv_net% 8
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 9. -/
def net9 : List (ℕ × ℕ) := conv_net% 9
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 10. -/
def net10 : List (ℕ × ℕ) := conv_net% 10
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 11. -/
def net11 : List (ℕ × ℕ) := conv_net% 11
set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 12. -/
def net12 : List (ℕ × ℕ) := conv_net% 12

/-- **The conversion network for a ring size** `n ∈ [6, 14]` (empty otherwise). -/
def netFor : ℕ → List (ℕ × ℕ)
  | 6 => net6 | 7 => net7 | 8 => net8 | 9 => net9 | 10 => net10 | 11 => net11 | 12 => net12
  | 13 => net13 | 14 => net14
  | _ => []

namespace Kempe

/-- **One Kempe round** on the packed layout of a ring of size `n`: a coverage pass, then the
colour-permutation closure in the base-3 layout, converted back. -/
def round (n : ℕ) (net : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ConvNet.apply net (orbit (n - 1) (ConvNet.applyInv net (pass n r)))

/-- **Iterated rounds**: `rounds n net j r` runs `j` rounds from `r` (no early stop). -/
def rounds (n : ℕ) (net : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, r => r
  | j + 1, r => rounds n net j (round n net r)

end Kempe

/-- **Start of the check**: `some (n, c, r₀)` with the ring size `n`, the base-3 contract set
`c` and the packed ring-trace set `r₀` of the configuration, when the program and contract
pass the structural tests; `none` otherwise. -/
def checkStart (cf : Config) : Option (ℕ × ℕ × ℕ) :=
  match contractProg cf with
  | none => none
  | some cpc =>
    let n := cprsize cf.prog
    let t := Trace3.ofProg cf.prog
    let c := Trace3.ofProg cpc
    if configProg cf.prog && t.D == n && c.D == n then
      some (n, Kempe.dropLast n c.vec, ConvNet.apply (netFor n) (Kempe.dropLast n t.vec))
    else none

/-- The packed start set of `cf` (`0` when `checkStart` fails). -/
def checkStartSet (cf : Config) : ℕ := ((checkStart cf).map fun s => s.2.2).getD 0

/-- **Finishing from a checkpoint**: from the packed set `r` (a state reached from
`checkStart cf`), run the closure loop with early stop. -/
def checkFrom (fuel : ℕ) (cf : Config) (r : ℕ) : Bool :=
  match checkStart cf with
  | none => false
  | some (n, c, _) => Kempe.closure n (netFor n) c fuel r

/-- **Checkpoint rounds**: `checkRounds cf j r` runs `j` Kempe rounds from the packed set `r`
with the network for the ring size of `cf`. -/
def checkRounds (cf : Config) (j r : ℕ) : ℕ :=
  let n := cprsize cf.prog
  Kempe.rounds n (netFor n) j r

/-- **The reducibility check**: `checkConfig cf = true` when `cf.prog` is a configuration
program, its contract is valid with contracted program `cpc` on a ring of the same size, and
the Kempe closure loop (fuel `fuel`) covers every ring trace of `cpc`. -/
def checkConfig (fuel : ℕ) (cf : Config) : Bool :=
  match contractProg cf with
  | none => false
  | some cpc =>
    let n := cprsize cf.prog
    let t := Trace3.ofProg cf.prog
    let c := Trace3.ofProg cpc
    configProg cf.prog && t.D == n && c.D == n &&
      Kempe.closure n (netFor n) (Kempe.dropLast n c.vec)
        fuel (ConvNet.apply (netFor n) (Kempe.dropLast n t.vec))

namespace CheckMeta

open Lean Elab Term Meta

/-- `nat_eval% e` evaluates the closed natural-number term `e` at elaboration time (compiled
code) and elaborates to the resulting number, as a tree of literals of at most 4096 bits joined
by `ConvNet.orShift` (see `ConvNetMeta.natToTreeExpr`; one huge literal would make C emission
quadratic). It produces untrusted data: every use is checked by the kernel through an equation
proved by `decide +kernel`. -/
syntax (name := natEvalStx) "nat_eval%" term : term

/-- Elaborator for `nat_eval%`. -/
@[term_elab natEvalStx] meta unsafe def elabNatEval : TermElab := fun stx _ => do
  let e ← elabTerm stx[1] (some (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← evalExpr Nat (mkConst ``Nat) e
  return ConvNetMeta.natToTreeExpr v

end CheckMeta

end MetaMathlibExt.FourColor
