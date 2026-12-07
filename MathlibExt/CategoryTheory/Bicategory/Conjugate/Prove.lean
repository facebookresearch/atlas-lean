/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Conjugate.Basic
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public meta section


/-!
# Conjugate normalizer

The `conjugate` tactic pushes `conjugateEquiv` through bicategorical pasting.
It is proof-producing: each step builds an equality using the step lemmas in
`Basic.lean`, registry rules tagged `@[conjugate]`, and synthesized adjunctions
from `@[conjugate_adj]`.

Architecture: registry lookup filtered by head symbol, adjunction synthesis from
explicit hints / local context / tagged constants, recursive splitting of
composites via `step_comp`, peeling of `ofIsoLeft` on source/target, flip
between `hom` and `inv` via `inv_of` family, and bounded recursion.
-/

namespace CategoryTheory.Bicategory.Conjugate

open Lean Meta Elab Tactic Term
open CategoryTheory Category Bicategory

initialize registerTraceClass `conjugate
initialize registerTraceClass `conjugate.close

/-- Recognise `conjugateEquiv adjT adjS Φ` as `DFunLike.coe _ Φ`. -/
private def matchConj? (e : Expr) : Option (Expr × Expr × Expr) := do
  guard <| e.isAppOfArity ``DFunLike.coe 6
  let f := e.getArg! 4
  guard <| f.isAppOfArity ``conjugateEquiv 10
  return (f.getArg! 8, f.getArg! 9, e.getArg! 5)

/-- Build `conjugateEquiv adjT adjS Φ`. -/
private def mkConj (adjT adjS Φ : Expr) : MetaM Expr := do
  mkAppM ``DFunLike.coe #[← mkAppM ``conjugateEquiv #[adjT, adjS], Φ]

/-- Extract left and right 1-cells from an adjunction term `adj : l ⊣ r`. -/
private def adjParts (adj : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType adj))
  unless ty.isAppOfArity ``Adjunction 6 do
    throwError "conjugate: not an adjunction: {adj} : {ty}"
  return (ty.getArg! 4, ty.getArg! 5)

/-- Try to infer the `Quiver.Hom` type of a 2-cell expression `e`, up to WHNF.
Returns `some homType` when `e` is a 2-cell, otherwise `none`. -/
private def homApp? (e : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType e)
  if ty.isAppOfArity ``Quiver.Hom 4 then return some ty
  let ty ← whnfR ty
  if ty.isAppOfArity ``Quiver.Hom 4 then return some ty
  return none

/-- If `e` is `Adjunction.ofIsoLeft _ iso`, return `(baseAdj, iso)` where `baseAdj`
is the underlying adjunction and `iso` is the re-presenting iso. -/
private def matchOfIsoLeft? (e : Expr) : Option (Expr × Expr) := do
  guard <| e.isAppOf ``Adjunction.ofIsoLeft
  let args := e.getAppArgs
  guard <| args.size ≥ 2
  return (args[args.size - 2]!, args[args.size - 1]!)

/-- Unfold reducible definitions in an adjunction term up to `fuel`, stopping at
structural constructors `comp`, `ofIsoLeft`, `id`, `prod`, `mapAdjunction`, `mk`. -/
private partial def unfoldAdj (adj : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel == 0 then return adj
  let f := adj.getAppFn
  match f with
  | .const n _ =>
    if n == ``Adjunction.comp || n == ``Adjunction.ofIsoLeft || n == ``Adjunction.id
        || n == ``Adjunction.prod || n == ``Pseudofunctor.mapAdjunction
        || n == ``Adjunction.mk then
      return adj
    match ← unfoldDefinition? adj with
    | some adj' => unfoldAdj adj' (fuel - 1)
    | none => return adj
  | _ => return adj

/-- Configuration for the `conjugate` normalizer: explicit hints, tagged rules,
and fuel for recursive search. Hints are user-supplied equalities, rules are
`@[conjugate]` lemmas, `adjsComposite`/`adjsOther` are adjunction constants
classified by whether their left adjoint is a composite. -/
structure Cfg where
  /-- Explicit `conjugateEqn` hints supplied via `using` clause. -/
  hints : Array Expr := #[]
  /-- Tagged `conjugate` rules from the environment, as `(headSym, ruleName)`. -/
  rules : Array (Name × Name) := #[]
  /-- Adjunctions whose left adjoint is a composite `f ≫ g`, tried first. -/
  adjsComposite : Array Name := #[]
  /-- Remaining adjunctions, tried after composite ones. -/
  adjsOther : Array Name := #[]
  /-- Fuel for bounded recursion when peeling `ofIsoLeft` and composites. -/
  fuel : Nat := 200

/-- Reader monad carrying `Cfg` over `MetaM`. -/
private abbrev ConjM := ReaderT Cfg MetaM

/-- Try to accept term `h : l' ⊣ r'` as adjunction for target left adjoint `l`
when `l'` is definitionally equal to `l`. Returns `some h` on success. -/
private def tryAdjTerm (h : Expr) (l : Expr) : MetaM (Option Expr) := do
  try
    let (f, _) ← adjParts h
    if ← withDefault (isDefEq f l) then return some h else return none
  catch _ => return none

/-- Whether the left adjoint of named constant `n : l ⊣ r` is a composite
`f ≫ g` (7-arity `CategoryStruct.comp`). Used to prioritize constants. -/
private def isCompositeAdj (n : Name) : MetaM Bool := do
  try
    let info ← getConstInfo n
    let (_, _, ty) ← forallMetaTelescope info.type
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Adjunction 6 do return false
    let l ← whnfR (ty.getArg! 4)
    return l.isAppOfArity ``CategoryStruct.comp 7
  catch _ => return false

mutual

/-- Try to synthesize an adjunction for `l` from named constant `n`, solving
instance and sub-adjunction metavariables via `synthAdj` with `fuel` and
rejecting if result is defeq to `forbid`. -/
private partial def tryAdjConst (n : Name) (l : Expr) (fuel : Nat) (forbid : Option Expr) :
    ConjM (Option Expr) := do
  try
    let c ← mkConstWithFreshMVarLevels n
    let (mvars, bis, ty) ← forallMetaTelescope (← inferType c)
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Adjunction 6 do return none
    unless ← withDefault (isDefEq (ty.getArg! 4) l) do return none
    for (m, bi) in mvars.zip bis do
      let mid := m.mvarId!
      if ← mid.isAssigned then continue
      let mty ← whnfR (← instantiateMVars (← mid.getType))
      if bi == .instImplicit then
        match ← trySynthInstance mty with
        | .some inst => mid.assign inst
        | _ => return none
      else if mty.isAppOfArity ``Adjunction 6 then
        let sub ← synthAdj (← instantiateMVars (mty.getArg! 4)) (fuel - 1)
        unless ← isDefEq m sub do return none
    let e ← instantiateMVars (mkAppN c mvars)
    if e.hasExprMVar then return none
    if let some bad := forbid then
      if ← withDefault (isDefEq e bad) then return none
    return some e
  catch _ => return none

/-- Synthesize an adjunction for 1-cell `l`, trying hints, composite-shaped
tagged constants first, `comp` breakdown, local context, other constants, then
definitional unfolding, bounded by `fuel`. Throws when no candidate found. -/
private partial def synthAdj (l : Expr) (fuel : Nat := 30)
    (forbid : Option Expr := none) : ConjM Expr := do
  if fuel == 0 then throwError "conjugate: adjunction synthesis ran out of fuel at {l}"
  let l ← instantiateMVars l
  let lr ← whnfR l
  if lr.isAppOfArity ``CategoryStruct.id 3 then
    return ← mkAppM ``Adjunction.id #[lr.getArg! 2]
  if let some ty ← homApp? l then
    if ← withDefault (isDefEq (ty.getArg! 2) (ty.getArg! 3)) then
      let cand ← mkAppM ``CategoryStruct.id #[ty.getArg! 2]
      if ← withDefault (isDefEq cand l) then
        return ← mkAppM ``Adjunction.id #[ty.getArg! 2]
  for h in (← read).hints do
    if let some r ← tryAdjTerm h l then
      if let some bad := forbid then
        if ← withDefault (isDefEq r bad) then continue
      return r
  if lr.isAppOfArity ``CategoryStruct.comp 7 then
    for n in (← read).adjsComposite do
      if let some r ← tryAdjConst n l (fuel - 1) forbid then return r
  if lr.isAppOfArity ``CategoryStruct.comp 7 then
    let a ← synthAdj (lr.getArg! 5) (fuel - 1)
    let b ← synthAdj (lr.getArg! 6) (fuel - 1)
    return ← mkAppM ``Adjunction.comp #[a, b]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let some r ← tryAdjTerm ldecl.toExpr l then
      if let some bad := forbid then
        if ← withDefault (isDefEq r bad) then continue
      return r
  for n in (← read).adjsOther do
    if let some r ← tryAdjConst n l (fuel - 1) forbid then return r
  if l.getAppFn.isConst then
    if let some l' ← unfoldDefinition? l then
      if l' != l then
        return ← synthAdj l' (fuel - 1) forbid
  let hs := (← read).hints
  let mut tried : Array MessageData := #[]
  for h in hs do
    try
      let (f, _) ← adjParts h
      tried := tried.push m!"{h} : left adjoint {f}"
    catch _ => tried := tried.push m!"{h} : not an adjunction"
  let extra : MessageData :=
    if hs.isEmpty then m!"" else m!"\nHints tried: {tried.toList}"
  throwError "conjugate: no adjunction known for the intermediate 1-cell{indentExpr l}\n\
    Supply one with `conjugate [adj]`, put it in the local context, or tag its definition \
    `@[conjugate_adj]`.{extra}"

end

/-- Collect subterms of `e` that are `conjugateEquiv` applications, via single traversal. -/
private partial def conjSubterms (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let rec go (e : Expr) (out : Array Expr) : Array Expr :=
    if (matchConj? e).isSome then out.push e
    else match e with
      | .app f a => go a (go f out)
      | .lam _ t b _ => go b (go t out)
      | .forallE _ t b _ => go b (go t out)
      | .letE _ t v b _ => go b (go v (go t out))
      | .mdata _ b => go b out
      | .proj _ _ b => go b out
      | _ => out
  out := go e out
  return out

/-- Replace all `conjugateEquiv` subterms of `rhs` via `norm`, which yields
`(normalized, equalityProof)`, using `kabstract` + `congrArg` to accumulate a single `Eq` proof. -/
private def rewriteSubterms (rhs : Expr)
    (norm : Expr → ConjM (Expr × Expr)) : ConjM (Expr × Expr) := do
  let subs := conjSubterms rhs
  let mut cur := rhs
  let mut pf ← mkEqRefl rhs
  for s in subs do
    let ty ← inferType s
    let absBody ← kabstract cur s
    unless absBody.hasLooseBVars do continue
    let (s', ps) ← norm s
    let motive := Expr.lam `x ty absBody .default
    let step ← mkAppM ``congrArg #[motive, ps]
    cur := absBody.instantiate1 s'
    pf ← mkEqTrans pf step
  return (cur, pf)

/-- Normalize a 2-cell term using a fixed simp set of bicategorical coherence
isos, returning `(normalizedExpr, equalityProof)`. -/
private def preNormalize (Φ : Expr) : MetaM (Expr × Expr) := do
  let lemmas : Array Name :=
    #[``bicategoricalComp, ``bicategoricalIsoComp,
      ``BicategoricalCoherence.refl_iso, ``BicategoricalCoherence.assoc_iso,
      ``BicategoricalCoherence.assoc'_iso, ``BicategoricalCoherence.left_iso,
      ``BicategoricalCoherence.left'_iso, ``BicategoricalCoherence.right_iso,
      ``BicategoricalCoherence.right'_iso, ``BicategoricalCoherence.whiskerLeft_iso,
      ``BicategoricalCoherence.whiskerRight_iso,
      ``Iso.trans_hom, ``Iso.trans_inv, ``Iso.symm_hom, ``Iso.symm_inv,
      ``Iso.refl_hom, ``Iso.refl_inv,
      ``whiskerLeftIso_hom, ``whiskerLeftIso_inv,
      ``whiskerRightIso_hom, ``whiskerRightIso_inv,
      ``Category.assoc, ``Category.id_comp, ``Category.comp_id]
  let mut thms : SimpTheorems := {}
  for n in lemmas do
    thms ← try thms.addConst n catch _ => thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := { decide := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let r ← simp Φ ctx
  match r.1.proof? with
  | some p => return (r.1.expr, p)
  | none => return (Φ, ← mkEqRefl Φ)

/-- Return the constant name of the head of `e`, or `.anonymous` if not a const. -/
private def headName (e : Expr) : Name :=
  match e.getAppFn with
  | .const n _ => n
  | _ => .anonymous

/-- Whether a 2-cell is a generator for the conjugate tactic: an fvar, possibly
under `Iso.hom` / `Iso.inv`. -/
private def isGenerator (e : Expr) : Bool :=
  if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5 then
    (e.getArg! 4).getAppFn.isFVar
  else
    e.getAppFn.isFVar

mutual

/-- Try to apply a `@[conjugate]` rule `n` to goal `adjT, adjS, Φ`, checking
argument and adjunction defeq, synthesizing instance mvars and recursively
normalizing RHS subterms. -/
private partial def tryRule (n : Name) (adjT adjS Φ : Expr) (fuel : Nat) (red : Bool) :
    ConjM (Option (Expr × Expr)) := do
  try
    let c ← mkConstWithFreshMVarLevels n
    let (mvars, bis, ty) ← forallMetaTelescope (← inferType c)
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Eq 3 do return none
    let some (rA, rB, rΦ) := matchConj? (ty.getArg! 1) | return none
    let ok ← if red then withReducibleAndInstances (isDefEq rΦ Φ)
      else withDefault (isDefEq rΦ Φ)
    unless ok do
      if !red then
        trace[conjugate] "{n}: argument did not match:{indentExpr rΦ}\nvs{indentExpr Φ}"
      return none
    unless ← withDefault (isDefEq rA adjT) do
      trace[conjugate] "{n}: argument matched but the source adjunction did not:\
        {indentExpr rA}\nvs{indentExpr adjT}"
      return none
    unless ← withDefault (isDefEq rB adjS) do
      trace[conjugate] "{n}: argument matched but the target adjunction did not:\
        {indentExpr rB}\nvs{indentExpr adjS}"
      return none
    for (m, bi) in mvars.zip bis do
      if bi == .instImplicit then
        let mid := m.mvarId!
        unless ← mid.isAssigned do
          match ← trySynthInstance (← mid.getType) with
          | .some inst => mid.assign inst
          | _ => return none
    let pf ← instantiateMVars (mkAppN c mvars)
    if pf.hasExprMVar then return none
    let rhs ← instantiateMVars (ty.getArg! 2)
    let (rhs', pfRhs) ← rewriteSubterms rhs (fun s => do
      let some (a, b, x) := matchConj? s | throwError "conjugate: internal"
      conjNF a b x (fuel - 1))
    return some (rhs', ← mkEqTrans pf pfRhs)
  catch ex =>
    trace[conjugate] "{n}: raised {ex.toMessageData}"
    return none

/-- Main normal-form recursion for `conjugateEquiv adjT adjS Φ`: identity, comp
splitting via `step_comp`, registry lookup, `Iso.hom`/`inv` flipping, `ofIsoLeft`
peeling on source/target, unfolding of iso projections, generator fallback.
Returns `(normalized, equalityProof)`. Fuel-bounded. -/
private partial def conjNF (adjT adjS Φ : Expr) (fuel : Nat) : ConjM (Expr × Expr) := do
  if fuel == 0 then throwError "conjugate: recursion budget exhausted"
  let Φ ← instantiateMVars Φ
  let adjT ← instantiateMVars adjT
  let adjS ← instantiateMVars adjS
  if Φ.isAppOfArity ``CategoryStruct.id 3 then
    if ← isDefEq adjT adjS then
      let pf ← mkAppOptM ``conjugateEquiv_id
        #[none, none, none, none, none, none, adjT]
      let ty ← whnfR (← inferType pf)
      return (ty.getArg! 2, pf)
  if Φ.isAppOfArity ``CategoryStruct.comp 7 then
    let β := Φ.getArg! 5
    let α := Φ.getArg! 6
    let mid := Φ.getArg! 3
    let adjM ← synthAdj mid
    let (Ψα, pα) ← conjNF adjT adjM α (fuel - 1)
    let (Ψβ, pβ) ← conjNF adjM adjS β (fuel - 1)
    let pf ← mkAppM ``step_comp #[adjT, adjM, adjS, α, β, pα, pβ]
    return (← mkAppM ``CategoryStruct.comp #[Ψα, Ψβ], pf)
  let cfg ← read
  let h := headName Φ
  let cands := cfg.rules.filterMap (fun (n, hn) => if hn == h then some n else none)
    ++ cfg.rules.filterMap (fun (n, hn) => if hn == h then none else some n)
  for red in [true, false] do
    for n in cands do
      if let some r ← tryRule n adjT adjS Φ fuel red then return r
  if Φ.isAppOfArity ``Iso.inv 5 then
    let X := Φ.getArg! 4
    if let some r ← tryFlip adjT adjS X true fuel then return r
  if Φ.isAppOfArity ``Iso.hom 5 then
    let X := Φ.getArg! 4
    if let some r ← tryFlip adjT adjS X false fuel then return r
  let adjT' ← unfoldAdj adjT
  if let some (inner, e) := matchOfIsoLeft? adjT' then
    let eInv ← mkAppM ``Iso.inv #[e]
    let mid ← inferType eInv >>= fun t => do
      let t ← whnfR t; pure (t.getArg! 2)
    let adjM ← synthAdj mid (forbid := some adjT')
    let (_, pα) ← conjNF inner adjM eInv (fuel - 1)
    let (_, pβ) ← conjNF adjM adjS Φ (fuel - 1)
    let pf ← mkAppM ``step_comp #[inner, adjM, adjS, eInv, Φ, pα, pβ]
    let pf ← mkAppM ``step_ofIsoLeft_src #[inner, adjS, e, Φ, pf]
    let ty ← whnfR (← inferType pf)
    return (ty.getArg! 2, pf)
  let adjS' ← unfoldAdj adjS
  if let some (inner, e) := matchOfIsoLeft? adjS' then
    let eHom ← mkAppM ``Iso.hom #[e]
    let mid ← inferType eHom >>= fun t => do
      let t ← whnfR t; pure (t.getArg! 3)
    let adjM ← synthAdj mid (forbid := some adjS')
    let (_, pα) ← conjNF adjT adjM Φ (fuel - 1)
    let (_, pβ) ← conjNF adjM inner eHom (fuel - 1)
    let pf ← mkAppM ``step_comp #[adjT, adjM, inner, Φ, eHom, pα, pβ]
    let pf ← mkAppM ``step_ofIsoLeft_tgt #[adjT, inner, e, Φ, pf]
    let ty ← whnfR (← inferType pf)
    return (ty.getArg! 2, pf)
  if Φ.isAppOfArity ``Iso.hom 5 || Φ.isAppOfArity ``Iso.inv 5 then
    let isHom := Φ.isAppOfArity ``Iso.hom 5
    let X := Φ.getArg! 4
    let notProj : Bool ← match X.getAppFn with
      | .const n _ => do pure (← getProjectionFnInfo? n).isNone
      | _ => pure false
    if notProj then
      if let some X' ← unfoldDefinition? X then
        let raw ← mkAppM (if isHom then ``Iso.hom else ``Iso.inv) #[X']
        let Φ' ← withReducible (whnf raw)
        let (Φ'', hΦ) ← preNormalize Φ'
        unless Φ'' == Φ do
          let (Ψ, p) ← conjNF adjT adjS Φ'' (fuel - 1)
          let p' ← mkAppM ``step_arg #[adjT, adjS, hΦ, p]
          return (Ψ, ← mkAppM ``step_arg #[adjT, adjS, ← mkEqRefl Φ, p'])
  if isGenerator Φ then
    let e ← mkConj adjT adjS Φ
    return (e, ← mkEqRefl e)
  throwError "conjugate: no rule pushes conjugation through{indentExpr Φ}\n\
    between the adjunctions{indentExpr adjT}\nand{indentExpr adjS}\n\
    Tag the missing atom `@[conjugate]`, or use `conjugate_nf` and finish by hand."

/-- Try to flip an `Iso.hom` / `Iso.inv` equation using the opposite-direction
normal form and the `inv_of` / `hom_of` family. -/
private partial def tryFlip (adjT adjS X : Expr) (isInv : Bool) (fuel : Nat) :
    ConjM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  try
    let other ← if isInv then mkAppM ``Iso.hom #[X] else mkAppM ``Iso.inv #[X]
    let (Ψ, p) ← conjNFNoFlip adjS adjT other (fuel - 1)
    if Ψ.isAppOfArity ``Iso.hom 5 then
      let Y := Ψ.getArg! 4
      let lem := if isInv then ``inv_of else ``hom_of
      let pf ← mkAppM lem #[adjS, adjT, X, Y, p]
      return some (← mkAppM (if isInv then ``Iso.inv else ``Iso.inv) #[Y], pf)
    if Ψ.isAppOfArity ``Iso.inv 5 then
      let Y := Ψ.getArg! 4
      let lem := if isInv then ``inv_of' else ``hom_of'
      let pf ← mkAppM lem #[adjS, adjT, X, Y, p]
      return some (← mkAppM ``Iso.hom #[Y], pf)
    return none
  catch _ => return none

/-- Registry-only normal form, without `ofIsoLeft` peeling or flipping, used to
avoid infinite loops in `tryFlip`. -/
private partial def conjNFNoFlip (adjT adjS Φ : Expr) (fuel : Nat) : ConjM (Expr × Expr) := do
  if fuel == 0 then throwError "conjugate: recursion budget exhausted"
  let cfg ← read
  let h := headName Φ
  let cands := cfg.rules.filterMap (fun (n, hn) => if hn == h then some n else none)
    ++ cfg.rules.filterMap (fun (n, hn) => if hn == h then none else some n)
  for red in [true, false] do
    for n in cands do
      if let some r ← tryRule n adjT adjS Φ fuel red then return r
  throwError "conjugate: no rule for the flipped form{indentExpr Φ}"

end

/-- For a `@[conjugate]` rule name, return the head symbol of its argument `Φ`,
or `.anonymous` on failure. Enables head-filtered lookup. -/
private def ruleHead (n : Name) : MetaM Name := do
  try
    let info ← getConstInfo n
    let (_, _, ty) ← forallMetaTelescope info.type
    let ty ← whnfR ty
    let some (_, _, rΦ) := matchConj? (ty.getArg! 1) | return .anonymous
    return headName rΦ
  catch _ => return .anonymous

/-- Parse goal `g : conjugateEquiv _ _ _ = _` into `(adjT, adjS, Φ, rhs)`, throwing
if goal is not an equality of a conjugate. -/
private def getConjGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``Eq 3 do
    throwError "conjugate: the goal is not an equation"
  let some (adjT, adjS, Φ) := matchConj? (ty.getArg! 1) |
    throwError "conjugate: the left-hand side of the goal is not an application of \
      `conjugateEquiv`"
  return (adjT, adjS, Φ, ty.getArg! 2)

/-- Build `Cfg` from hint exprs, reading `@[conjugate]` rules and
`@[conjugate_adj]` constants from the environment, classifying adj constants into
composite vs other shapes. -/
private def mkCfg (hints : Array Expr) : MetaM Cfg := do
  let rules ← (← getConjugateRules).mapM fun n => return (n, ← ruleHead n)
  let adjs ← getConjugateAdjs
  let mut comp := #[]
  let mut other := #[]
  for n in adjs do
    if ← isCompositeAdj n then comp := comp.push n else other := other.push n
  return { hints := hints, rules := rules, adjsComposite := comp, adjsOther := other }

/-- Core driver for `conjugate_nf` family: parse goal, build config, pre-normalize
argument, run `conjNF`, then assign goal to `Eq.trans` of pre-norm proof and new
goal `normalForm = rhs`. Returns `(normalForm, newGoal)`. -/
private def conjugateNFCore (g : MVarId) (hints : Array Expr) : MetaM (Expr × MVarId) := do
  let (adjT, adjS, Φ₀, rhs) ← getConjGoal g
  let cfg ← mkCfg hints
  let (Φ, hΦ) ← preNormalize Φ₀
  let (Ψ, pf₁) ← (conjNF adjT adjS Φ cfg.fuel).run cfg
  let pf ← mkAppM ``step_arg #[adjT, adjS, hΦ, pf₁]
  let newTy ← mkEq Ψ rhs
  let newGoal ← mkFreshExprSyntheticOpaqueMVar newTy
  g.assign (← mkEqTrans pf newGoal)
  return (Ψ, newGoal.mvarId!)

/-- Tactic `conjugate_nf [hints]` reduces the left side of a `conjugateEquiv`
equation to normal form, leaving the residual `normalForm = rhs` as a new goal. -/
syntax (name := conjugateNF) "conjugate_nf" (" [" term,* "]")? : tactic
/-- Tactic `conjugate [hints]` normalizes and closes the residual by `rfl`,
`bicategory`, or `simp` + `bicategory`. -/
syntax (name := conjugateTac) "conjugate" (" [" term,* "]")? : tactic
/-- Show the normal form of `conjugateEquiv` without closing main goal:
`conjugate?` logs the form. -/
syntax (name := conjugateShow) "conjugate?" (" [" term,* "]")? : tactic
/-- Explicit-closing variant: `conjugate_close [def₁, …]` unfolds the named
definitions then tries coherence and whisker-contraction closure. -/
syntax (name := conjugateClose) "conjugate_close" " ["
  Lean.Parser.Tactic.simpLemma,+ "]" : tactic

/-- Elaborate optional `[hint, …]` syntax into array of Expr. -/
private def elabHints (stx : Option (Array Term)) : TacticM (Array Expr) := do
  match stx with
  | none => return #[]
  | some ts => ts.mapM fun t => Term.withSynthesize <| Term.elabTerm t none

elab_rules : tactic
  | `(tactic| conjugate_nf $[[$ts,*]]?) => do
    let hints ← elabHints (ts.map (·.getElems))
    liftMetaTactic fun g => do
      let (_, g') ← conjugateNFCore g hints
      return [g']

elab_rules : tactic
  | `(tactic| conjugate? $[[$ts,*]]?) => do
    let hints ← elabHints (ts.map (·.getElems))
    let g ← getMainGoal
    let (Ψ, g') ← conjugateNFCore g hints
    logInfo m!"conjugate: normal form is{indentExpr Ψ}"
    replaceMainGoal [g']

/-- Close residual goal after `conjugate` via `rfl` or `bicategory` with a
fallback `simp only` for associativity/identity coherence. -/
private def closeResidue (g : MVarId) : TacticM Unit := do
  let ty ← instantiateMVars (← g.getType)
  let gs ←
    try
      Tactic.run g do
        evalTactic (← `(tactic|
          first
            | (rfl; done)
            | (bicategory; done)
            | (simp only [Category.assoc, Category.id_comp, Category.comp_id]; bicategory; done)))
    catch _ =>
      pure [g]
  unless gs.isEmpty do
    throwError "conjugate: the normal form is not the right-hand side of the goal:\
      {indentExpr ty}\n\
      Use `conjugate?` to see the normal form, or `conjugate_nf` to finish by hand."

/-- Close residual goal after explicit unfolding list:
`conjugate_close [def₁, …]` checks each name occurs, then `simp only` with
coherence lemmas, tries `bicategory`, then contraction via whisker fusion lemmas. -/
private def closeExplicitResidue (names : Array Name) (nameStx : Array Ident)
    (simpStx : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let env ← getEnv
  for (name, stx) in names.zip nameStx do
    unless env.find? name matches some (.defnInfo _) do
      throwErrorAt stx
        "conjugate_close: `{name}` is not an unfoldable definition"
  unless names.any fun name =>
      (ty.find? fun | .const n _ => n == name | _ => false).isSome do
    throwError "conjugate_close: none of the explicit definitions occurs in the residual goal"
  let initial ← saveState
  try
    evalTactic (← `(tactic| simp only [$simpStx,*, bicategoricalComp, bicategoricalIsoComp,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
        BicategoricalCoherence.right'_iso, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
        Category.assoc]))
    let afterUnfold ← saveState
    try
      evalTactic (← `(tactic| (bicategory; done)))
      trace[conjugate.close] "closed by the coherence branch"
      return
    catch _ =>
      afterUnfold.restore
    for _ in [0:4] do
      evalTactic (← `(tactic| try simp only [← Bicategory.whiskerLeft_comp,
          ← Bicategory.comp_whiskerRight,
          ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
          Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
          whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
          Category.assoc]))
      if (← getGoals).isEmpty then
        trace[conjugate.close] "closed by the contraction branch"
        return
    evalTactic (← `(tactic| (bicategory; done)))
    trace[conjugate.close] "closed by the contraction branch"
  catch _ =>
    initial.restore
    throwError "conjugate_close: explicit unfolding and structural closure did not solve the goal:\
      {indentExpr ty}"

elab_rules : tactic
  | `(tactic| conjugate_close [$defs,*]) => do
    let simpStx := defs.getElems
    let nameStx ← simpStx.mapM fun stx =>
      match stx with
      | `(Parser.Tactic.simpLemma| $name:ident) => pure name
      | _ => throwErrorAt stx
          "conjugate_close: the explicit list accepts definition names only"
    let resolved ← nameStx.mapM fun stx => realizeGlobalConstNoOverload stx
    let initial ← saveState
    try
      closeExplicitResidue resolved nameStx simpStx
    catch ex =>
      initial.restore
      throw ex

elab_rules : tactic
  | `(tactic| conjugate $[[$ts,*]]?) => do
    let hints ← elabHints (ts.map (·.getElems))
    let g ← getMainGoal
    let (_, g') ← conjugateNFCore g hints
    replaceMainGoal []
    closeResidue g'

/-- Diagnostic command `#conjugate_rules` lists `@[conjugate]` rules with their
argument head symbols, and `@[conjugate_adj]` constants classified into
composite-shaped (tried first) vs other. -/
elab "#conjugate_rules" : command => do
  let rules ← Command.liftCoreM getConjugateRules
  let adjs ← Command.liftCoreM getConjugateAdjs
  Command.liftTermElabM do
    let mut comp := #[]
    let mut other := #[]
    for n in adjs do
      if ← isCompositeAdj n then comp := comp.push n else other := other.push n
    let heads ← rules.mapM fun n => return m!"\n  {n}  ⟵ argument head: {← ruleHead n}"
    logInfo m!"@[conjugate] push-through rules ({rules.size}):\
      {MessageData.joinSep heads.toList ""}\n\n\
      @[conjugate_adj] composite-shaped ({comp.size}, tried before structural bracketing): \
      {comp.toList}\n\n\
      @[conjugate_adj] other ({other.size}, tried after): {other.toList}"

/-- Tactic `conjugate_adj? t` tries to synthesize an adjunction for the 1-cell `t`
and logs the produced adjunction and its left adjoint, or failure. -/
elab "conjugate_adj?" t:term : tactic => Tactic.withMainContext do
  let l ← instantiateMVars (← Term.withSynthesize <| Term.elabTerm t none)
  let cfg ← mkCfg #[]
  try
    let adj ← (synthAdj l).run cfg
    logInfo m!"conjugate_adj?: for{indentExpr l}\nsynthesis produced{indentExpr adj}\n\
      with left adjoint{indentExpr (← adjParts adj).1}"
  catch ex =>
    logInfo m!"conjugate_adj?: FAILED for{indentExpr l}\n{ex.toMessageData}"

/-- Command `#conjugate_adj? t` — same as tactic version but as a command, for
interactive probing of adjunction synthesis. -/
elab "#conjugate_adj?" t:term : command =>
  Command.liftTermElabM do
    let l ← Term.withSynthesize <| Term.elabTerm t none
    let l ← instantiateMVars l
    let cfg ← mkCfg #[]
    try
      let adj ← (synthAdj l).run cfg
      logInfo m!"#conjugate_adj?: for{indentExpr l}\nsynthesis produced{indentExpr adj}\n\
        with left adjoint{indentExpr (← adjParts adj).1}"
    catch ex =>
      logInfo m!"#conjugate_adj?: FAILED for{indentExpr l}\n{ex.toMessageData}"

end CategoryTheory.Bicategory.Conjugate

end
