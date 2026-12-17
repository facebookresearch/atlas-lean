/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines

/-!
# Savitch's midpoint recursion as a register program

A register program (`Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Cmd`) that decides
reachability in a graph whose vertices are the bitstrings of a fixed width $W$, presented by
routines: `stepC` tests whether there is an edge between the codes in `U` and `V`, `accC` tests
whether the code in `M` is accepting, and `initC` writes the initial code into `U`. The registers
are `SReg ⊕ Q`: the program's own registers `SReg` and the registers `Q` of the routines.

The procedure `REACH` decides whether the code in `V` is reachable from the code in `U` within
`2 ^ k` steps, where `k` is the length of the unary register `K`, by Savitch's midpoint recursion:
at level `0` it tests equality or an edge, and at level `k + 1` the procedure `ENUM` enumerates
every midpoint `m` of width $W$ (a bit at a time, the remaining width in the unary register `DM`)
and calls `REACH` at level `k` on `(U, m)` and, if that succeeds, on `(m, V)`, saving its locals
on the stack register `SV` as self-delimiting blocks. The procedure `TOP` enumerates every code
`m`, and calls `REACH` at level $W$ on the initial code and `m` when `m` is accepting. The flag
`F` accumulates the answers.

## Main definitions

- `Cslib.Complexity.Savitch.SReg`, `Cslib.Complexity.Savitch.SPr`: registers and procedures.
- `Cslib.Complexity.Savitch.savBody`: the procedure bodies, given the edge and acceptance routines.
- `Cslib.Complexity.Savitch.savMain`: the main command, given the initial-code routine.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-- **Registers of the Savitch program.** `U` and `V` hold the endpoints, `M` the midpoint (or
target) under enumeration, `DM` the remaining enumeration width in unary, `K` the level in unary,
`F` the answer flag, `WID` the width $W$ in unary, `SV` the stack of saved locals, and `Y`, `EA`,
`EB` are scratch registers. -/
inductive SReg
  | U | V | M | DM | K | F | WID | SV | Y | EA | EB
  deriving DecidableEq

/-- The registers of the Savitch program form a finite type. -/
instance instFintypeSReg : Fintype SReg :=
  Fintype.ofList [.U, .V, .M, .DM, .K, .F, .WID, .SV, .Y, .EA, .EB] (by intro x; cases x <;> simp)

/-- **Procedures of the Savitch program.** `REACH` is the midpoint recursion, `ENUM` enumerates
the midpoints and `TOP` enumerates the targets. -/
inductive SPr
  | REACH | ENUM | TOP
  deriving DecidableEq

/-- The procedures of the Savitch program form a finite type. -/
instance instFintypeSPr : Fintype SPr :=
  Fintype.ofList [.REACH, .ENUM, .TOP] (by intro x; cases x <;> simp)

/-- **Commands of the Savitch program** over the registers `SReg ⊕ Q`, oracles `J` and the
procedures `SPr`. -/
abbrev SavCm (Q J : Type) := Cmd (SReg ⊕ Q) J SPr

variable {Q J : Type}

open SReg

/-- **Saving the locals.** Pushes copies of `U`, `V` and `M`, in this order, onto `SV` as
self-delimiting blocks. -/
def saveLocals : SavCm Q J :=
  cpBlk (.inl U) (.inl SV) (.inl Y) ;; cpBlk (.inl V) (.inl SV) (.inl Y) ;;
    cpBlk (.inl M) (.inl SV) (.inl Y)

/-- **Restoring the locals.** Clears `U` and `V` and pops the saved `M`, `V` and `U` off `SV`. -/
def restoreLocals : SavCm Q J :=
  clr (.inl U) ;; clr (.inl V) ;; popBlk (.inl SV) (.inl M) (.inl Y) ;;
    popBlk (.inl SV) (.inl V) (.inl Y) ;; popBlk (.inl SV) (.inl U) (.inl Y)

/-- **First recursive call.** Runs `REACH` on `(U, M)`, saving and restoring the locals. -/
def callFirst : SavCm Q J :=
  saveLocals ;; clr (.inl V) ;; mvo (.inl M) (.inl V) (.inl Y) ;; .proc .REACH ;; restoreLocals

/-- **Second recursive call.** Runs `REACH` on `(M, V)`, saving and restoring the locals. -/
def callSecond : SavCm Q J :=
  saveLocals ;; clr (.inl U) ;; mvo (.inl M) (.inl U) (.inl Y) ;; .proc .REACH ;; restoreLocals

/-- **Visiting a code.** If the flag `F` is `false`, replaces it by the answer of `c1` and, when
that answer is `true`, by the answer of `c2`; a flag `true` is kept. -/
def visitCode (c1 c2 : SavCm Q J) : SavCm Q J :=
  .ifh (.inl F) .skip
    (clr (.inl F) ;; c1 ;; .ifh (.inl F) .skip .skip (clr (.inl F) ;; c2)) .skip

/-- **Branching of an enumeration.** Extends `M` by `false` and by `true`, running procedure `p`
on both, with one unit less of remaining width in `DM`. -/
def branchMid (p : SPr) : SavCm Q J :=
  .pop (.inl DM) ;; .push (.inl M) false ;; .proc p ;; .pop (.inl M) ;; .push (.inl M) true ;;
    .proc p ;; .pop (.inl M) ;; .push (.inl DM) true

/-- **Body of an enumeration.** Visits the code in `M` with `c` when no width remains in `DM`,
and branches otherwise. -/
def enumBody (c : SavCm Q J) (p : SPr) : SavCm Q J := .ifh (.inl DM) c (branchMid p) (branchMid p)

/-- **Level zero.** Sets `F` to `U = V`, and, when that fails, to the answer of the edge routine
`stepC`. -/
def reachBase (stepC : SavCm Q J) : SavCm Q J :=
  cp (.inl U) (.inl EA) (.inl Y) ;; cp (.inl V) (.inl EB) (.inl Y) ;;
    eqR (.inl EA) (.inl EB) (.inl F) ;; .ifh (.inl F) .skip (clr (.inl F) ;; stepC) .skip

/-- **A positive level.** Lowers the level, sets `F` to `false`, enumerates the midpoints over the
full width, and restores the level. -/
def reachRec : SavCm Q J :=
  .pop (.inl K) ;; .push (.inl F) false ;; cp (.inl WID) (.inl DM) (.inl Y) ;; .proc .ENUM ;;
    clr (.inl DM) ;; .push (.inl K) true

/-- **Procedure bodies of the Savitch program,** given the edge routine `stepC` and the
acceptance routine `accC`. -/
def savBody (stepC accC : SavCm Q J) : SPr → SavCm Q J
  | .REACH => .ifh (.inl K) (reachBase stepC) reachRec reachRec
  | .ENUM => enumBody (visitCode callFirst callSecond) .ENUM
  | .TOP => enumBody (visitCode accC callFirst) .TOP

/-- **Main command of the Savitch program,** given the initial-code routine `initC`: writes the
initial code into `U`, sets the level to $W$, and enumerates the targets with `TOP`. -/
def savMain (initC : SavCm Q J) : SavCm Q J :=
  initC ;; cp (.inl WID) (.inl K) (.inl Y) ;; .push (.inl F) false ;;
    cp (.inl WID) (.inl DM) (.inl Y) ;; .proc .TOP

end Cslib.Complexity.Savitch
