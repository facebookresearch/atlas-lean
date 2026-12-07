/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
import Lean.Elab.Tactic

/-! # Direct construction of full equality-Iso proofs from the selected structural syntax -/

namespace CategoryTheory

open Lean Meta Elab Tactic CategoryTheory Bicategory

private def structuralView (e : Expr) : Expr × Array Expr :=
  let rec go (fuel : Nat) (e : Expr) (args : Array Expr) :=
    match fuel with
    | 0 => (e.consumeMData, args)
    | fuel + 1 => match e.consumeMData with
      | .app f a => go fuel f (#[a] ++ args)
      | f => (f, args)
  go 64 e #[]

private def structuralProof (fuel : Nat) (e : Expr) : MetaM Expr := do
  match fuel with
  | 0 => throwError "finite selected structural Iso required"
  | fuel + 1 =>
    let (head, xs) := structuralView e
    let name := match head with | .const n _ => n | _ => Name.anonymous
    if name == ``Iso.refl then
      return ← mkAppOptM ``isEqualityTransport_refl (xs.map some)
    if name == ``eqToIso then
      return ← mkAppOptM ``isEqualityTransport_eqToIso (xs.map some)
    if name == ``Iso.symm && xs.size == 5 then
      let h ← structuralProof fuel xs[4]!
      return ← mkAppOptM ``isEqualityTransport_symm ((xs ++ #[h]).map some)
    if name == ``Iso.trans && xs.size == 7 then
      let hE ← structuralProof fuel xs[5]!
      let hU ← structuralProof fuel xs[6]!
      return ← mkAppOptM ``isEqualityTransport_trans ((xs ++ #[hE, hU]).map some)
    if name == ``Bicategory.whiskerLeftIso && xs.size == 9 then
      let h ← structuralProof fuel xs[8]!
      return ← mkAppOptM ``isEqualityTransport_whiskerLeft ((xs ++ #[h]).map some)
    if name == ``Bicategory.whiskerRightIso && xs.size == 9 then
      let h ← structuralProof fuel xs[7]!
      return ← mkAppOptM ``isEqualityTransport_whiskerRight ((xs.pop ++ #[h, xs[8]!]).map some)
    let lemmaName := if name == ``Bicategory.associator then ``isEqualityTransport_associator
      else if name == ``Bicategory.leftUnitor then ``isEqualityTransport_leftUnitor
      else if name == ``Bicategory.rightUnitor then ``isEqualityTransport_rightUnitor
      else Name.anonymous
    unless lemmaName.isAnonymous do
      return ← mkAppOptM lemmaName
        ((xs.extract 0 2).map some ++ #[none] ++ (xs.extract 2 xs.size).map some)
    throwError "selected structural Iso lemma required for {name}"

/-- Prove equality transport for a complete Iso built from the selected structural operations. -/
elab (name := equalityIsoStructural) "equality_iso_structural" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let (head, args) := structuralView target
    unless head.isConstOf ``IsEqualityTransport && args.size == 5 do
      throwError "actual complete equality-Iso target required"
    let proof ← structuralProof 512 args[4]!
    replaceMainGoal (← goal.apply proof)

end CategoryTheory
