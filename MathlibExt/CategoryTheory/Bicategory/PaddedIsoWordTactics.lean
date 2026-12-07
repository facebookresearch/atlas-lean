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
# Complete Iso word construction through actual chosen bicategorical connectors

The builder keeps the entire input Isos, actual boundary objects and chosen
coherence instances. Local certificates keep each actual whole supplied Iso.
Only recognized coherence constructors are certified from strict associators
and unitors. Every result is a standard proof term checked by Lean's kernel.
The ordinary header imports the tactic API and the checker's Mathlib options.
Fully qualified Name literals
locate the accepted mathematical declarations in the caller's environment.
-/

namespace CategoryTheory.BicategoricalIsoWordTactics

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

/-- Expose only identity wrappers and local let heads of the same complete term. -/
private def headAliases : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, _ => throwError "finite complete identity/local-let heads required"
  | fuel + 1, e => do
    let e := (← instantiateMVars e).consumeMData
    if let .letE _ _ value body _ := e then
      return ← headAliases fuel (body.instantiate1 value)
    let (fn, args) := isoView e
    if fn.isConstOf ``id && args.size == 2 then
      return ← headAliases fuel args[1]!
    if fn.isFVar then
      let decl ← fn.fvarId!.getDecl
      if let some value := decl.value? then
        return ← headAliases fuel (mkAppN value args)
    return e

/-- This key orders candidate searches; every selected certificate still matches the entire actual Iso. -/
private def isoCoreHead (e : Lean.Expr) : Lean.Name := Id.run do
  let mut current := e
  for _ in [:32] do
    let (fn, args) := isoView current
    if fn.isConstOf `CategoryTheory.Iso.symm && args.size == 5 then
      current := args[4]!
    else if fn.isConstOf `CategoryTheory.Bicategory.whiskerLeftIso && args.size == 9 then
      current := args[8]!
    else if fn.isConstOf `CategoryTheory.Bicategory.whiskerRightIso && args.size == 9 then
      current := args[7]!
    else if fn.isConstOf `CategoryTheory.PrelaxFunctor.map₂Iso && !args.isEmpty then
      current := args.back!
    else
      return match fn with | .const name _ => name | _ => Lean.Name.anonymous
  return Lean.Name.anonymous

private def exprArg (args : Array Lean.Expr) (i : Nat) : Lean.Meta.MetaM Lean.Expr := do
  match args[i]? with
  | some e => return e
  | none => throwError "actual complete argument {i} absent from {args.size}"

private def syntaxApp (source : Lean.Name) (levels : List Lean.Level)
    (decl : Lean.Name) (args : Array Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let src := (← getConstInfo source).levelParams
  let dst := (← getConstInfo decl).levelParams
  unless levels.length == src.length do
    throwError "actual structural universe count differs for {source}"
  if !dst.all (src.contains ·) then
    let proof ← mkAppOptM decl (args.map some)
    let proof ← instantiateMVars proof
    let inferred := proof.getAppFn.constLevels!
    unless inferred.all (fun u => levels.any (fun v => u.isEquiv v)) do
      throwError "matching complete structural universes required"
    return proof
  let us ← dst.mapM fun n =>
    match levels[src.idxOf n]? with
    | some u => pure u
    | none => throwError "actual structural universe absent for {n}"
  return mkAppN (mkConst decl us) args

private def coherenceProof (fuel : Nat) (K : Lean.Expr) : TacticM Lean.Expr := do
  let mut K ← instantiateMVars K
  for _ in [:32] do
    K ← headAliases fuel K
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

/-- Probe the actual connector without requiring strictness merely to try a decomposition. -/
private def coherenceProof? : Nat → Lean.Expr → TacticM (Option Lean.Expr)
  | 0, _ => throwError "finite actual coherence instance required"
  | fuel + 1, K => do
    let (fn, xs) := isoView (← headAliases fuel K)
    if fn.isConstOf `CategoryTheory.BicategoricalCoherence.refl then
      return some (← coherenceProof (fuel + 1) K)
    if fn.isConstOf `CategoryTheory.BicategoricalCoherence.whiskerLeft ||
        fn.isConstOf `CategoryTheory.BicategoricalCoherence.whiskerRight then
      let some _ ← coherenceProof? fuel (← exprArg xs (xs.size - 1)) | return none
      return some (← coherenceProof (fuel + 1) K)
    unless [
        `CategoryTheory.BicategoricalCoherence.tensorRight,
        `CategoryTheory.BicategoricalCoherence.tensorRight',
        `CategoryTheory.BicategoricalCoherence.left,
        `CategoryTheory.BicategoricalCoherence.left',
        `CategoryTheory.BicategoricalCoherence.right,
        `CategoryTheory.BicategoricalCoherence.right',
        `CategoryTheory.BicategoricalCoherence.assoc,
        `CategoryTheory.BicategoricalCoherence.assoc'].contains (fn.constName?.getD .anonymous) do
      return none
    if xs.size < 2 then return none
    let some _ ← coherenceProof? fuel (← exprArg xs (xs.size - 1)) | return none
    let strictType ← syntaxApp fn.constName! fn.constLevels!
      `CategoryTheory.Bicategory.Strict (xs.extract 0 2)
    let some _ ← synthInstance? strictType | return none
    return some (← coherenceProof (fuel + 1) K)

/-- A failed candidate restores all backtrackable tactic state; hard guards still propagate. -/
private def tryWordProof (action : TacticM (Option (Lean.Expr × Lean.Expr))) :
    TacticM (Option (Lean.Expr × Lean.Expr)) := do
  let saved ← Tactic.saveState
  try
    let result ← action
    if result.isNone then saved.restore (restoreInfo := true)
    return result
  catch ex =>
    saved.restore (restoreInfo := true)
    throw ex

/-- Search complete equality certificates through their actual recursive continuation. -/
private def searchEqualityIso (fuel : Nat) (E : Lean.Expr)
    (accept : Lean.Expr → TacticM (Option (Lean.Expr × Lean.Expr))) :
    TacticM (Option (Lean.Expr × Lean.Expr)) := do
  match fuel with
  | 0 => throwError "finite complete Iso syntax required"
  | fuel + 1 =>
    let E ← headAliases fuel E
    let (fn, xs) := isoView E
    let core := isoCoreHead E
    for preferMatchingCore in #[true, false] do
      for localDecl in (← getLCtx) do
        let (cf, cs) := isoView (← instantiateMVars localDecl.type)
        if cf.isConstOf `CategoryTheory.IsEqualityTransport && cs.size == 5 then
          let result? ← tryWordProof do
            let certificate ← headAliases fuel cs[4]!
            let (ef, _) := isoView certificate
            let matchesHeadAndCore := fn == ef && isoCoreHead certificate == core
            if matchesHeadAndCore != preferMatchingCore then return none
            unless certificate == E || (← withReducible (isDefEq certificate E)) do
              return none
            accept (mkFVar localDecl.fvarId)
          if let some result := result? then return some result
    let n := match fn with | .const n _ => n | _ => Lean.Name.anonymous
    let expected := if n == `CategoryTheory.Iso.refl then 3
      else if n == `CategoryTheory.eqToIso then 5
      else if n == `CategoryTheory.Iso.symm then 5 else if n == `CategoryTheory.Iso.trans then 7
      else if n == `CategoryTheory.Bicategory.whiskerLeftIso ||
          n == `CategoryTheory.Bicategory.whiskerRightIso ||
          n == `CategoryTheory.Bicategory.associator then 9
      else if n == `CategoryTheory.Bicategory.leftUnitor ||
          n == `CategoryTheory.Bicategory.rightUnitor then 5 else 0
    if expected != 0 && xs.size != expected then
      throwError "the actual complete {n} arguments are required"
    if n == `CategoryTheory.Iso.refl then
      return ← tryWordProof do
        let proof ← syntaxApp n fn.constLevels! `CategoryTheory.isEqualityTransport_refl xs
        accept proof
    if n == `CategoryTheory.eqToIso then
      return ← tryWordProof do
        let proof ← syntaxApp n fn.constLevels! `CategoryTheory.isEqualityTransport_eqToIso xs
        accept proof
    if n == `CategoryTheory.Iso.symm then
      return ← tryWordProof do
        searchEqualityIso fuel xs[4]! fun h => do
          let proof ← syntaxApp n fn.constLevels!
            `CategoryTheory.isEqualityTransport_symm (xs ++ #[h])
          accept proof
    if n == `CategoryTheory.Iso.trans then
      return ← tryWordProof do
        searchEqualityIso fuel xs[5]! fun hE => do
          searchEqualityIso fuel xs[6]! fun hU => do
            let proof ← syntaxApp n fn.constLevels!
              `CategoryTheory.isEqualityTransport_trans (xs ++ #[hE, hU])
            accept proof
    if n == `CategoryTheory.Bicategory.whiskerLeftIso then
      return ← tryWordProof do
        searchEqualityIso fuel xs[8]! fun h => do
          let proof ← syntaxApp n fn.constLevels!
            `CategoryTheory.isEqualityTransport_whiskerLeft (xs ++ #[h])
          accept proof
    if n == `CategoryTheory.Bicategory.whiskerRightIso then
      return ← tryWordProof do
        searchEqualityIso fuel xs[7]! fun h => do
          let proof ← syntaxApp n fn.constLevels!
            `CategoryTheory.isEqualityTransport_whiskerRight (xs.pop ++ #[h, xs[8]!])
          accept proof
    let lemmaName := if n == `CategoryTheory.Bicategory.associator then
        `CategoryTheory.isEqualityTransport_associator
      else if n == `CategoryTheory.Bicategory.leftUnitor then
        `CategoryTheory.isEqualityTransport_leftUnitor
      else if n == `CategoryTheory.Bicategory.rightUnitor then
        `CategoryTheory.isEqualityTransport_rightUnitor
      else Lean.Name.anonymous
    unless lemmaName.isAnonymous do
      return ← tryWordProof do
        let strictType ← syntaxApp n fn.constLevels!
          `CategoryTheory.Bicategory.Strict (xs.extract 0 2)
        let some strict ← synthInstance? strictType | return none
        let proof ← syntaxApp n fn.constLevels! lemmaName
          (xs.extract 0 2 ++ #[strict] ++ xs.extract 2 xs.size)
        accept proof
    if (fn.isConstOf `CategoryTheory.bicategoricalIso ||
        fn.isConstOf `CategoryTheory.BicategoricalCoherence.iso) && xs.size == 7 then
      return ← tryWordProof do
        let some proof ← coherenceProof? fuel xs[6]! | return none
        accept proof
    return none

/-- Retain the equality-existence gate independently of any requested whole word. -/
private def equalityIso (fuel : Nat) (E : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let result? ← searchEqualityIso fuel E (fun proof => pure (some (proof, proof)))
  return result?.map Prod.fst

private def wordApp (levels : List Lean.Level) (decl : Lean.Name) (args : Array Lean.Expr) :
    Lean.Meta.MetaM Lean.Expr := do
  let src := (← getConstInfo
    `CategoryTheory.IsTransportedIsoWord).levelParams
  let dst := (← getConstInfo decl).levelParams
  unless dst.all (src.contains ·) do throwError "matching complete word universes required"
  unless levels.length == src.length do
    throwError "actual word universe count: expected {src.length}, received {levels.length}"
  let us ← dst.mapM fun n =>
    match levels[src.idxOf n]? with
    | some u => pure u
    | none => throwError "actual original universe absent for {n}"
  return mkAppN (mkConst decl us) args

/-- Keep the complete requested-word constraint through every recursive candidate choice. -/
private def searchWordProof (fuel : Nat) (levels : List Lean.Level)
    (region nil E : Lean.Expr) (requestedWord : Option Lean.Expr)
    (bs : Array Lean.Expr)
    (accept : Lean.Expr → Lean.Expr → TacticM (Option (Lean.Expr × Lean.Expr))) :
    TacticM (Option (Lean.Expr × Lean.Expr)) := do
  match fuel with
  | 0 => throwError "finite complete pasting syntax required"
  | fuel + 1 =>
    let E ← headAliases fuel E
    unless bs.size == 4 do throwError "the complete original Iso boundaries are required"
    let acceptWord := fun word proof => do
      match requestedWord with
      | none => pure ()
      | some requested =>
        unless ← isDefEq word requested do return none
      accept word proof
    let (fn, xs) := isoView E
    let core := isoCoreHead E
    for preferMatchingCore in #[true, false] do
      for localDecl in (← getLCtx) do
        let (cf, cs) := isoView (← instantiateMVars localDecl.type)
        if cf.isConstOf `CategoryTheory.IsTransportedIsoWord && cs.size == 6 then
          let certificate ← headAliases fuel cs[4]!
          let (ef, _) := isoView certificate
          let matchesHeadAndCore := fn == ef && isoCoreHead certificate == core
          if matchesHeadAndCore == preferMatchingCore then
            let result? ← tryWordProof do
              let certificateMatches ← withReducible do
                unless certificate == E || (← isDefEq certificate E) do return false
                match requestedWord with
                | none => return true
                | some requested => return ← isDefEq cs[5]! requested
              if !certificateMatches then return none
              acceptWord cs[5]! (mkFVar localDecl.fvarId)
            if let some result := result? then return some result
    let equalityResult? ← searchEqualityIso fuel E fun h => do
      let proof ← wordApp levels
        `CategoryTheory.isTransportedIsoWord_empty (bs ++ #[E, h])
      acceptWord nil proof
    if let some result := equalityResult? then return some result
    if fn.isConstOf `CategoryTheory.bicategoricalIsoComp && xs.size == 11 then
      let decomposition? ← tryWordProof do
        searchWordProof fuel levels region nil xs[9]! none
          #[bs[0]!, bs[1]!, xs[4]!, xs[5]!] fun Rs hE => do
            searchWordProof fuel levels region nil xs[10]! none
              #[bs[0]!, bs[1]!, xs[6]!, xs[7]!] fun Ss hU => do
                let some hK ← coherenceProof? fuel xs[8]! | return none
                let word ← mkAppOptM ``List.append #[some region, some Rs, some Ss]
                let proof ← syntaxApp `CategoryTheory.bicategoricalIsoComp fn.constLevels!
                  `CategoryTheory.isTransportedIsoWord_bicategoricalIsoComp
                  (xs ++ #[Rs, Ss, hK, hE, hU])
                acceptWord word proof
      if let some result := decomposition? then return some result
    if fn.isConstOf `CategoryTheory.Iso.trans && xs.size == 7 then
      let decomposition? ← tryWordProof do
        searchWordProof fuel levels region nil xs[5]! none (xs.extract 0 4) fun Rs hE => do
          searchWordProof fuel levels region nil xs[6]! none
            #[xs[0]!, xs[1]!, xs[3]!, xs[4]!] fun Ss hU => do
              let word ← mkAppOptM ``List.append #[some region, some Rs, some Ss]
              let proof ← wordApp levels `CategoryTheory.isTransportedIsoWord_trans
                (xs ++ #[Rs, Ss, hE, hU])
              acceptWord word proof
      if let some result := decomposition? then return some result
    return ← tryWordProof do
      let atom ← wordApp levels `CategoryTheory.isoWordRegionOf (bs ++ #[E])
      let word ← mkAppOptM ``List.cons #[some region, some atom, some nil]
      let proof ← wordApp levels `CategoryTheory.isTransportedIsoWord_single (bs ++ #[E])
      let some result ← acceptWord word proof | return none
      -- Match the requested atom and its recursive continuation before testing this actual Iso.
      let actualIso ← instantiateMVars E
      let equalityState ← Tactic.saveState
      let equality ← equalityIso fuel actualIso
      let matchedIso ← instantiateMVars actualIso
      equalityState.restore (restoreInfo := true)
      if equality.isSome && actualIso == matchedIso then return none
      return some result

private def wordProof (fuel : Nat) (levels : List Lean.Level)
    (region nil E : Lean.Expr) (requestedWord : Option Lean.Expr)
    (bs : Array Lean.Expr) : TacticM (Lean.Expr × Lean.Expr) := do
  let some result ← searchWordProof fuel levels region nil E requestedWord bs
      (fun word proof => pure (some (word, proof))) |
    throwError "the constructed certificate does not match the requested complete Iso word"
  return result

private def closePaddedIsoWord : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let target ← headAliases 512 target
    let target ← if target.getAppFn.isLambda then whnf target else pure target
    let (fn, params) := isoView target
    unless fn.isConstOf `CategoryTheory.IsTransportedIsoWord &&
          params.size == 6 do
      throwError "the complete original Iso word is required"
    let region ← mkAppOptM `CategoryTheory.IsoWordRegion
      #[some params[0]!, some params[1]!]
    let nil ← mkAppOptM ``List.nil #[some region]
    let (_, proof) ← wordProof 512 fn.constLevels! region nil params[4]! (some params[5]!)
      (params.extract 0 4)
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "the complete word proof has unresolved expression variables"
    check proof .default
    unless ← isDefEq (← inferType proof) target do
      throwError "the constructed certificate does not match the requested complete Iso word"
    goal.assign proof
    replaceMainGoal []

/-- Construct the whole supplied Iso word from its actual local and structural certificates. -/
elab (name := paddedIsoWord) "padded_iso_word" : tactic => closePaddedIsoWord

private def boundaryTransport (E : Lean.Expr) : TacticM Lean.Expr := do
  let (fn, xs) := isoView (← headAliases 512 E)
  if fn.isConstOf `CategoryTheory.eqToIso && xs.size == 5 then
    return ← syntaxApp `CategoryTheory.eqToIso fn.constLevels!
      `CategoryTheory.isEqualityTransport_eqToIso xs
  if fn.isConstOf `CategoryTheory.Iso.refl && xs.size == 3 then
    return ← syntaxApp `CategoryTheory.Iso.refl fn.constLevels!
      `CategoryTheory.isEqualityTransport_refl xs
  if fn.isConstOf `CategoryTheory.Iso.symm && xs.size == 5 then
    let (inner, ys) := isoView (← headAliases 512 xs[4]!)
    unless inner.isConstOf `CategoryTheory.eqToIso && ys.size == 5 do
      throwError "the actual complete inverse equality cap is required"
    let h ← syntaxApp `CategoryTheory.eqToIso inner.constLevels!
      `CategoryTheory.isEqualityTransport_eqToIso ys
    return ← syntaxApp `CategoryTheory.Iso.symm fn.constLevels!
      `CategoryTheory.isEqualityTransport_symm (xs ++ #[h])
  throwError "the actual complete reflexive or equality cap is required"

private def isoHead (E : Lean.Expr) (decl : Lean.Name) : TacticM Lean.Expr := do
  let some actual ← withTransparency .default (whnfUntil (← headAliases 512 E) decl) |
    throwError "the complete original {decl} pasting is required"
  return actual

private def actualWhiskeredWord (E input : Lean.Expr) (right : Bool) : TacticM Lean.Expr := do
  let source := if right then `CategoryTheory.Bicategory.whiskerRightIso
    else `CategoryTheory.Bicategory.whiskerLeftIso
  let decl := if right then `CategoryTheory.isTransportedIsoWord_whiskerRight
    else `CategoryTheory.isTransportedIsoWord_whiskerLeft
  let (head, args) := isoView (← isoHead E source)
  unless head.isConstOf source && args.size == 9 do
    throwError "the actual complete nine-argument whiskered Iso is required"
  let (inputHead, inputArgs) := isoView (← instantiateMVars (← inferType input))
  unless inputHead.isConstOf `CategoryTheory.IsTransportedIsoWord && inputArgs.size == 6 do
    throwError "the complete original input word certificate is required"
  return ← syntaxApp source head.constLevels! decl (args ++ #[inputArgs[5]!, input])

private def exactPaddedIsoWordProof (target input : Lean.Expr) (schema : Lean.Name)
    (action : Option Bool := none) :
    TacticM Lean.Expr := do
  let (fn, params) := isoView target
  unless fn.isConstOf `CategoryTheory.IsTransportedIsoWord && params.size == 6 do
    throwError "the complete original Iso word is required"
  let (outerHead, outer) := isoView (← isoHead params[4]! `CategoryTheory.Iso.trans)
  unless outerHead.isConstOf `CategoryTheory.Iso.trans && outer.size == 7 do
    throwError "the actual whole source equality cap is required"
  let (tailHead, tail) := isoView (← isoHead outer[6]! `CategoryTheory.Iso.trans)
  unless tailHead.isConstOf `CategoryTheory.Iso.trans && tail.size == 7 do
    throwError "the actual whole target equality cap is required"
  let (firstHead, first) := isoView (← isoHead tail[5]! `CategoryTheory.bicategoricalIsoComp)
  unless firstHead.isConstOf `CategoryTheory.bicategoricalIsoComp && first.size == 11 do
    throwError "the complete original three-Iso pasting is required"
  let (secondHead, second) := isoView (← isoHead first[10]! `CategoryTheory.bicategoricalIsoComp)
  unless secondHead.isConstOf `CategoryTheory.bicategoricalIsoComp && second.size == 11 do
    throwError "both actual chosen three-Iso connectors are required"
  let (sourceHead, sourceArgs) := isoView (← headAliases 512 first[9]!)
  let (targetHead, targetArgs) := isoView (← headAliases 512 second[10]!)
  unless sourceHead.isConstOf `CategoryTheory.Iso.refl && sourceArgs.size == 3 &&
      targetHead.isConstOf `CategoryTheory.Iso.refl && targetArgs.size == 3 do
    throwError "both entire original reflexive end Isos are required"
  let whole ← match action with
    | none => pure input
    | some right => actualWhiskeredWord second[9]! input right
  let (wholeHead, wholeArgs) := isoView (← instantiateMVars (← inferType whole))
  unless wholeHead.isConstOf `CategoryTheory.IsTransportedIsoWord && wholeArgs.size == 6 do
    throwError "the actual complete middle word certificate is required"
  let Rs := wholeArgs[5]!
  let hSource ← boundaryTransport first[9]!
  let hTarget ← boundaryTransport second[10]!
  let hFirstK ← coherenceProof 512 first[8]!
  let hSecondK ← coherenceProof 512 second[8]!
  let hBefore ← boundaryTransport outer[5]!
  let hAfter ← boundaryTransport tail[6]!
  let actual := first.extract 0 4 ++
    #[outer[2]!, first[4]!, first[5]!, second[4]!, second[5]!, second[6]!, second[7]!, outer[4]!,
      first[8]!, second[8]!, outer[5]!, first[9]!, second[9]!, second[10]!, tail[6]!, Rs,
      hBefore, hFirstK, hSource, whole, hSecondK, hTarget, hAfter]
  let proof ← syntaxApp `CategoryTheory.bicategoricalIsoComp firstHead.constLevels! schema actual
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then
    throwError "the complete original padded word has unresolved expression variables"
  check proof .default
  return proof

private def closeExactPaddedIsoWord (hWhole hSchema : Lean.Syntax)
    (action : Option Bool := none) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let whole ← Term.elabTerm hWhole none
    let schema ← resolveGlobalConstNoOverload hSchema
    goal.assign (← exactPaddedIsoWordProof target whole schema action)
    replaceMainGoal []

/-- Construct the whole original right-whiskered middle word from its actual nine full arguments. -/
elab (name := exactPaddedRightWord) "exact_padded_right_word" hInput:ident hSchema:ident : tactic =>
  closeExactPaddedIsoWord hInput hSchema (some true)

private def closeExactCompositePaddedIsoWord (hFirst hWhole hSchema : Lean.Syntax)
    (action : Option Bool := none) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← getMainTarget)
    let (fn, params) := isoView target
    unless fn.isConstOf `CategoryTheory.IsTransportedIsoWord && params.size == 6 do
      throwError "the complete original composite Iso word is required"
    let (outerHead, outer) := isoView (← isoHead params[4]! `CategoryTheory.Iso.trans)
    unless outerHead.isConstOf `CategoryTheory.Iso.trans && outer.size == 7 do
      throwError "the actual complete first Iso and padded tail are required"
    let first ← Term.elabTerm hFirst none
    let whole ← Term.elabTerm hWhole none
    let schema ← resolveGlobalConstNoOverload hSchema
    let (firstHead, firstArgs) := isoView (← instantiateMVars (← inferType first))
    let (wholeHead, wholeArgs) := isoView (← instantiateMVars (← inferType whole))
    unless firstHead.isConstOf `CategoryTheory.IsTransportedIsoWord && firstArgs.size == 6 &&
        wholeHead.isConstOf `CategoryTheory.IsTransportedIsoWord && wholeArgs.size == 6 do
      throwError "both complete original word certificates are required"
    let tailTarget := mkAppN fn
      #[outer[0]!, outer[1]!, outer[3]!, outer[4]!, outer[6]!, wholeArgs[5]!]
    let tailProof ← exactPaddedIsoWordProof tailTarget whole schema action
    let (tailHead, tailArgs) := isoView (← instantiateMVars (← inferType tailProof))
    unless tailHead.isConstOf `CategoryTheory.IsTransportedIsoWord && tailArgs.size == 6 do
      throwError "the actual complete padded tail word is required"
    let proof ← wordApp fn.constLevels! `CategoryTheory.isTransportedIsoWord_trans
      (outer ++ #[firstArgs[5]!, tailArgs[5]!, first, tailProof])
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "the complete original composite word has unresolved expression variables"
    check proof .default
    goal.assign proof
    replaceMainGoal []

/-- Keep the original first word and the whole second word under its actual full left action. -/
elab (name := exactCompositePaddedLeftWord) "exact_composite_padded_left_word"
    hFirst:ident hInput:ident hSchema:ident : tactic =>
  closeExactCompositePaddedIsoWord hFirst hInput hSchema (some false)


end CategoryTheory.BicategoricalIsoWordTactics
