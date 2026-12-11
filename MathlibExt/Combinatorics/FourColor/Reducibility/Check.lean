/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.CheckCore
public meta import MathlibExt.Combinatorics.FourColor.Reducibility.CheckCore
public meta import Lean.Elab.Term

/-!
# Checkpoint literals for the reducibility check

The term elaborator `nat_eval%` computes, at elaboration time, the packed state of a reducibility
check after some Kempe rounds, so that a long check can be split into segments whose start states
are literals. It accepts only the checkpoint expressions of the check: a natural-number literal or
literal tree, a constant whose value is one, `checkStartSet cf` and `checkRounds cf j r`, where
`cf` is a configuration (a constant whose value is a `parseConfig` or `Config.mk` application of
literals). It evaluates them with the compiled code of the check, and elaborates to the result
as a tree of literals of at most 4096 bits joined by `ConvNet.orShift` (one huge literal would
make the C emission of the module quadratic). Its output is untrusted data: each use enters a
proof only through an equation proved by `decide +kernel`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace CheckMeta

open Lean Elab Term Meta

/-- The constant definition value of `c`, if it has one. -/
meta def constValue? (c : Name) : MetaM (Option Expr) := do
  match (← getEnv).find? c with
  | some (.defnInfo d) => return some d.value
  | _ => return none

/-- Decode a natural number written as a literal, an `OfNat.ofNat` numeral, or a term that
`evalNat` reduces. -/
meta def decodeNat (e : Expr) : MetaM ℕ := do
  if let some n := e.rawNatLit? then return n
  if let some n := e.nat? then return n
  if let some n ← evalNat e then return n
  throwError "nat_eval%: cannot read a natural number from{indentExpr e}"

/-- Decode a Boolean literal. -/
meta def decodeBool (e : Expr) : MetaM Bool := do
  match (← whnfR e).constName? with
  | some ``Bool.true => return true
  | some ``Bool.false => return false
  | _ => throwError "nat_eval%: cannot read a Boolean from{indentExpr e}"

/-- Decode a list written with `List.cons` and `List.nil` (fuel `fuel` bounds its length). -/
meta def decodeList {α : Type} (f : Expr → MetaM α) : ℕ → Expr → MetaM (List α)
  | 0, _ => throwError "nat_eval%: list too long"
  | fuel + 1, e => do
    let e ← whnfR e
    if e.isAppOfArity ``List.nil 1 then return []
    else if e.isAppOfArity ``List.cons 3 then
      return (← f (e.getArg! 1)) :: (← decodeList f fuel (e.getArg! 2))
    else throwError "nat_eval%: cannot read a list from{indentExpr e}"

/-- Decode a construction step. -/
meta def decodeStep (e : Expr) : MetaM CpStep := do
  let e ← whnfR e
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``CpStep.r, 1 => return .r (← decodeNat e.appArg!)
  | some ``CpStep.r', 0 => return .r'
  | some ``CpStep.y, 0 => return .y
  | some ``CpStep.h, 0 => return .h
  | some ``CpStep.u, 0 => return .u
  | some ``CpStep.k, 0 => return .k
  | some ``CpStep.a, 0 => return .a
  | _, _ => throwError "nat_eval%: cannot read a construction step from{indentExpr e}"

/-- Decode a configuration: a constant (unfolded, `fuel` times at most), a `parseConfig`
application, or a `Config.mk` application of literals. -/
meta def decodeConfig : ℕ → Expr → MetaM Config
  | 0, e => throwError "nat_eval%: cannot read a configuration from{indentExpr e}"
  | fuel + 1, e => do
    let e := e.consumeMData
    if let some c := e.constName? then
      if let some v ← constValue? c then return ← decodeConfig fuel v
    if e.isAppOfArity ``parseConfig 3 then
      return parseConfig (← decodeBool (e.getArg! 0)) (← decodeList decodeNat 10000 (e.getArg! 1))
        (← decodeList decodeStep 10000 (e.getArg! 2))
    if e.isAppOfArity ``Config.mk 3 then
      return { sym := ← decodeBool (e.getArg! 0)
               contractRef := ← decodeList decodeNat 10000 (e.getArg! 1)
               prog := ← decodeList decodeStep 10000 (e.getArg! 2) }
    throwError "nat_eval%: cannot read a configuration from{indentExpr e}"

/-- Evaluate a checkpoint expression (fuel `fuel` bounds its depth): a literal or numeral, a
literal tree `ConvNet.orShift a b k`, a constant whose value is a checkpoint expression,
`checkStartSet cf` or `checkRounds cf j r`. The check itself runs as compiled code. -/
meta def evalCheckpoint : ℕ → Expr → MetaM ℕ
  | 0, e => throwError "nat_eval%: cannot evaluate{indentExpr e}"
  | fuel + 1, e => do
    let e := e.consumeMData
    if let some n := e.rawNatLit? then return n
    if let some n := e.nat? then return n
    if e.isAppOfArity ``ConvNet.orShift 3 then
      return ConvNet.orShift (← evalCheckpoint fuel (e.getArg! 0))
        (← evalCheckpoint fuel (e.getArg! 1)) (← decodeNat (e.getArg! 2))
    if e.isAppOfArity ``checkStartSet 1 then
      return checkStartSet (← decodeConfig 16 (e.getArg! 0))
    if e.isAppOfArity ``checkRounds 3 then
      return checkRounds (← decodeConfig 16 (e.getArg! 0)) (← decodeNat (e.getArg! 1))
        (← evalCheckpoint fuel (e.getArg! 2))
    if let some c := e.constName? then
      if let some v ← constValue? c then return ← evalCheckpoint fuel v
    throwError "nat_eval%: not a checkpoint expression{indentExpr e}"

/-- `nat_eval% e` evaluates the checkpoint expression `e` at elaboration time (see the module
documentation) and elaborates to its value as a tree of literals of at most 4096 bits joined by
`ConvNet.orShift`. Its output is untrusted: every use is checked by the kernel through an
equation proved by `decide +kernel`. -/
syntax (name := natEvalStx) "nat_eval%" term : term

/-- Elaborator for `nat_eval%`. -/
@[term_elab natEvalStx] meta def elabNatEval : TermElab := fun stx _ => do
  let e ← elabTerm stx[1] (some (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  return ConvNetMeta.natToTreeExpr (← evalCheckpoint 100000 e)

end CheckMeta

end MetaMathlibExt.FourColor
