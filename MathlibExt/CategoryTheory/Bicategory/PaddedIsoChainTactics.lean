/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Init

/-!
# Exact complete Iso chains with actual chosen bicategorical connectors

These two entrypoints keep every actual class, whole Iso and complete boundary.
The whole before/after connector certificates retain the arbitrary middle word.
Only recognized chosen coherence constructors are certified from strictness.
The complete constructed proof terms undergo Lean's ordinary kernel checking.
The ordinary header imports the tactic API and the checker's Mathlib options.
Fully qualified Name literals
locate the accepted mathematical declarations in the caller's environment.
-/

namespace CategoryTheory.BicategoricalIsoChainTactics

open Lean Meta Elab Tactic

private def isoView (e : Lean.Expr) : Lean.Expr × Array Lean.Expr :=
  let rec go (fuel : Nat) (f : Lean.Expr) (args : Array Lean.Expr) :=
    match fuel with
    | 0 => (f.consumeMData, args)
    | fuel + 1 =>
        match f.consumeMData with
        | .app g a => go fuel g (#[a] ++ args)
        | g => (g, args)
  go 64 e #[]

private def exprArg (args : Array Lean.Expr) (i : Nat) : Lean.Meta.MetaM Lean.Expr := do
  match args[i]? with
  | some e => return e
  | none => throwError "actual complete argument {i} absent from {args.size}"

private def syntaxApp (source : Lean.Name) (levels : List Lean.Level)
    (decl : Lean.Name) (args : Array Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let src := (← getConstInfo source).levelParams
  let dst := (← getConstInfo decl).levelParams
  unless dst.all (src.contains ·) do
    throwError "matching complete structural universes required"
  unless levels.length == src.length do
    throwError "actual structural universe count differs for {source}"
  let us ← dst.mapM fun n =>
    match levels[src.idxOf n]? with
    | some u => pure u
    | none => throwError "actual structural universe absent for {n}"
  return mkAppN (mkConst decl us) args

private def coherenceProof (fuel : Nat) (K : Lean.Expr) : TacticM Lean.Expr := do
  let mut K ← instantiateMVars K
  for _ in [:32] do
    let (fn, xs) := isoView K
    if fn.isConstOf ``inferInstance && !xs.isEmpty then
      K := xs.back!
    else if fn.isFVar then
      let localDecl ← fn.fvarId!.getDecl
      if let some value := localDecl.value? then
        K ← instantiateMVars (mkAppN value xs)
      else
        break
    else
      break
  match fuel with
  | 0 => throwError "finite actual coherence instance required"
  | fuel + 1 =>
    let (fn, xs) := isoView K
    let n := match fn with | .const n _ => n | _ => Lean.Name.anonymous
    if n == `CategoryTheory.BicategoricalCoherence.refl && xs.size == 5 then
      return ← syntaxApp n fn.constLevels! `CategoryTheory.isEqualityTransport_coherenceRefl xs
    let lemmaName :=
      if n == `CategoryTheory.BicategoricalCoherence.whiskerLeft then
        `CategoryTheory.isEqualityTransport_coherenceWhiskerLeft
      else if n == `CategoryTheory.BicategoricalCoherence.whiskerRight then
        `CategoryTheory.isEqualityTransport_coherenceWhiskerRight
      else if n == `CategoryTheory.BicategoricalCoherence.tensorRight then
        `CategoryTheory.isEqualityTransport_coherenceTensorRight
      else if n == `CategoryTheory.BicategoricalCoherence.tensorRight' then
        `CategoryTheory.isEqualityTransport_coherenceTensorRight'
      else if n == `CategoryTheory.BicategoricalCoherence.left then
        `CategoryTheory.isEqualityTransport_coherenceLeft
      else if n == `CategoryTheory.BicategoricalCoherence.left' then
        `CategoryTheory.isEqualityTransport_coherenceLeft'
      else if n == `CategoryTheory.BicategoricalCoherence.right then
        `CategoryTheory.isEqualityTransport_coherenceRight
      else if n == `CategoryTheory.BicategoricalCoherence.right' then
        `CategoryTheory.isEqualityTransport_coherenceRight'
      else if n == `CategoryTheory.BicategoricalCoherence.assoc then
        `CategoryTheory.isEqualityTransport_coherenceAssoc
      else if n == `CategoryTheory.BicategoricalCoherence.assoc' then
        `CategoryTheory.isEqualityTransport_coherenceAssoc'
      else Lean.Name.anonymous
    let whiskered := n == `CategoryTheory.BicategoricalCoherence.whiskerLeft ||
      n == `CategoryTheory.BicategoricalCoherence.whiskerRight
    let associated := n == `CategoryTheory.BicategoricalCoherence.assoc ||
      n == `CategoryTheory.BicategoricalCoherence.assoc'
    let expected := if whiskered then 9 else if associated then 11 else 7
    if lemmaName.isAnonymous || xs.size != expected then
      throwError "certificate for the actual complete coherence instance required: {n}"
    let hK ← coherenceProof fuel (← exprArg xs (xs.size - 1))
    if whiskered then
      return ← syntaxApp n fn.constLevels! lemmaName (xs ++ #[hK])
    let strictType ← syntaxApp n fn.constLevels!
        `CategoryTheory.Bicategory.Strict (xs.extract 0 2)
    let strict ← synthInstance strictType
    return ← syntaxApp n fn.constLevels! lemmaName
      (xs.extract 0 2 ++ #[strict] ++ xs.extract 2 xs.size ++ #[hK])

private def closeExactIsoWordSandwich (hBefore hMiddle hAfter : Lean.Syntax) :
    TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let (fn, params) := isoView target
    unless fn.isConstOf `CategoryTheory.IsTransportedIsoWord &&
          params.size == 6 do
      throwError "actual complete original Iso word required"
    let mut current := params[4]!
    let mut nodes : Array (Array Lean.Expr) := #[]
    for _ in [:6] do
      let (head, args) := isoView current
      unless head.isConstOf `CategoryTheory.bicategoricalIsoComp && args.size == 11 do
        throwError "the complete original seven-Iso pasting is required"
      nodes := nodes.push args
      current := args[10]!
    let (lastHead, lastArgs) := isoView current
    let (firstHead, firstArgs) := isoView nodes[0]![9]!
    unless firstHead.isConstOf `CategoryTheory.Iso.refl && firstArgs.size == 3 &&
        lastHead.isConstOf `CategoryTheory.Iso.refl && lastArgs.size == 3 do
      throwError "both complete original reflexive end caps are required"
    let before ← Term.elabTerm hBefore none
    let middle ← Term.elabTerm hMiddle none
    let after ← Term.elabTerm hAfter none
    let mut boundaries : Array Lean.Expr := #[]
    for args in nodes.extract 1 6 do
      boundaries := boundaries ++ #[args[4]!, args[5]!]
    let connectors := nodes.map (fun args => args[8]!)
    let isos := (nodes.extract 1 6).map (fun args => args[9]!)
    let actual := nodes[0]!.extract 0 4 ++ #[nodes[0]![4]!, nodes[0]![7]!] ++
      boundaries ++ connectors ++ isos ++ #[params[5]!, before, middle, after]
    let (head, _) := isoView params[4]!
    let proof ← syntaxApp `CategoryTheory.bicategoricalIsoComp head.constLevels!
      `CategoryTheory.isTransportedIsoWord_bicategoricalSandwich actual
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "complete original sandwich proof has unresolved expression variables"
    goal.assign proof
    replaceMainGoal []

/-- Build the complete original seven-Iso word from its whole outside connector proofs. -/
elab (name := exactIsoWordSandwich) "exact_iso_word_sandwich"
    hBefore:ident hMiddle:ident hAfter:ident : tactic =>
  closeExactIsoWordSandwich hBefore hMiddle hAfter

private def closeExactIsoConnector (hFirst hSecond : Lean.Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let (fn, params) := isoView target
    unless fn.isConstOf `CategoryTheory.IsEqualityTransport &&
          params.size == 5 do
      throwError "the actual complete equality connector is required"
    let mut current := params[4]!
    let mut nodes : Array (Array Lean.Expr) := #[]
    for _ in [:3] do
      let (head, args) := isoView current
      unless head.isConstOf `CategoryTheory.bicategoricalIsoComp && args.size == 11 do
        throwError "the complete original four-Iso connector is required"
      nodes := nodes.push args
      current := args[10]!
    let (firstHead, firstArgs) := isoView nodes[0]![9]!
    let (lastHead, lastArgs) := isoView current
    unless firstHead.isConstOf `CategoryTheory.Iso.refl && firstArgs.size == 3 &&
        lastHead.isConstOf `CategoryTheory.Iso.refl && lastArgs.size == 3 do
      throwError "both complete original connector end caps are required"
    let first ← Term.elabTerm hFirst none
    let second ← Term.elabTerm hSecond none
    let connectors := nodes.map (fun args => args[8]!)
    let certificates ← connectors.mapM (coherenceProof 512)
    let boundaries := #[nodes[1]![4]!, nodes[1]![5]!, nodes[2]![4]!, nodes[2]![5]!]
    let isos := #[nodes[1]![9]!, nodes[2]![9]!]
    let actual := nodes[0]!.extract 0 4 ++ #[nodes[0]![4]!, nodes[0]![7]!] ++
      boundaries ++ connectors ++ isos ++ certificates ++ #[first, second]
    let (head, _) := isoView params[4]!
    let proof ← syntaxApp `CategoryTheory.bicategoricalIsoComp head.constLevels!
      `CategoryTheory.isEqualityTransport_bicategoricalConnector actual
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "the complete original connector proof has unresolved expression variables"
    goal.assign proof
    replaceMainGoal []

/-- Certify the complete original four-Iso connector from its two whole step proofs. -/
elab (name := exactIsoConnector) "exact_iso_connector"
    hFirst:ident hSecond:ident : tactic => closeExactIsoConnector hFirst hSecond

end CategoryTheory.BicategoricalIsoChainTactics
