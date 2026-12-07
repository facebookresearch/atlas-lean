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

public import MathlibExt.CategoryTheory.Bicategory.Interchange.Fast
public import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Tactic

public meta section


/-!
# Normalize.Blocks — classification, traversal, and constraint proving for block normalization

This module provides classification of bicategorical 2-cells into
bicategorical structure, pseudofunctor constraints, and generators, with
precedence `gen` absorbs, `functor` beats `bicat`; instance-preserving
expression plumbing that rebuilds terms out of arguments of the term being
rewritten, reusing universe levels and `CategoryStruct` / `Category`
instances; right-spine aware flattening `flattenComp` vs `flattenSpine`
with `reassoc`/`nthTail` maintaining the spine invariant so the factor
list and expression tails agree; traversal `visit`/`visitFactor`/`goChain`
offering maximal constraint runs outside-in with whiskering transparency;
and constraint proving via `proveConstraintEq` which tries `bicategory`,
`functor_coherence`, and `bicat_merge` (merge direction of
`whiskerLeft_comp` / `comp_whiskerRight` for transport cancellation).

`Handler`/`RunMode`/`Cfg` control which runs are offered; `withRelaxedTransparency`
scopes the relaxed transparency rationale for block grouping; `byTactic`
checks real proof terms and rejects terms with `hasSorry` flag or metavariables.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory
open Mathlib.Tactic.FunctorCoherence

universe w v u

/-- Re-association, used to pull a run of factors out of a right-nested `≫`-chain.  Instantiated
with `mkAppOptM` from the site's own `Category` instance, never by unification. -/
theorem shift {C : Type u} [Category.{v} C] {W X Y Z : C} (p : W ⟶ X) (q : X ⟶ Y) (s : Y ⟶ Z) :
    p ≫ q ≫ s = (p ≫ q) ≫ s := (Category.assoc p q s).symm

/-! ### Classification -/

/-- Heads that make a factor purely bicategory-structural.  `BicategoricalCoherence.iso` is here
deliberately: a bare `⊗𝟙.hom` left behind by unfolding `⊗≫` is structure, not a generator. -/
def bicatStructuralHeads : Array Name :=
  #[``Iso.refl, ``Bicategory.associator, ``Bicategory.leftUnitor,
    ``Bicategory.rightUnitor, ``CategoryStruct.id, ``BicategoricalCoherence.iso,
    ``eqToHom, ``eqToIso]

/-- Heads that make a factor a *pseudofunctor constraint* — invisible to `bicategory`, visible to
`functor_coherence`. -/
def functorConstraintHeads : Array Name :=
  #[``Pseudofunctor.mapId, ``Pseudofunctor.mapComp]

/-- How a factor is classified.  `gen` absorbs; `functor` beats `bicat`. -/
inductive Kind where
  | bicat | functor | gen
  deriving BEq, Inhabited, Repr

instance : ToString Kind where
  toString
    | .bicat => "bicat"
    | .functor => "functor"
    | .gen => "gen"

/-- Join of kinds: `gen` absorbs, `functor` beats `bicat`. -/
def Kind.join : Kind → Kind → Kind
  | .gen, _ => .gen
  | _, .gen => .gen
  | .functor, _ => .functor
  | _, .functor => .functor
  | .bicat, .bicat => .bicat

/-- Strip an `Iso.hom` / `Iso.inv` wrapper. -/
def peelIso (e : Expr) : Expr :=
  if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5 then e.appArg! else e

private def headKind (core : Expr) : Option Kind :=
  match core.getAppFn with
  | .const n _ =>
      if bicatStructuralHeads.contains n then some .bicat
      else if functorConstraintHeads.contains n then some .functor
      else none
  | _ => none

/- Rebuild the selected projection from the inner Iso's own category,
instance, endpoints and universe levels. No instance is resynthesised. -/
private def isoComponent? (iso : Expr) (useInv : Bool) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType iso)
  unless ty.isAppOfArity ``Iso 4 do return none
  let .const _ levels := ty.getAppFn | return none
  let name := if useInv then ``Iso.inv else ``Iso.hom
  return some (mkAppN (mkConst name levels) (ty.getAppArgs.push iso))

/-- Classify a 2-cell. Whiskering is transparent; composition joins.
Iso wrappers preserve the kind of the actual hom/inv components. -/
partial def kindOf (e : Expr) : MetaM Kind := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    return Kind.join (← kindOf (e.getArg! 5)) (← kindOf (e.getArg! 6))
  if e.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
    return Kind.join (← kindOf (e.getArg! 9)) (← kindOf (e.getArg! 10))
  if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    return ← kindOf e.appArg!
  if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    return ← kindOf (e.getArg! 7)
  if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5 then
    let useInv := e.isAppOfArity ``Iso.inv 5
    let iso := e.appArg!
    let args := iso.getAppArgs
    if iso.isAppOf ``Iso.mk && args.size ≥ 4 then
      return ← kindOf args[args.size - (if useInv then 3 else 4)]!
    if iso.isAppOf ``Iso.symm && args.size > 0 then
      if let some component ← isoComponent? args[args.size - 1]! (!useInv) then
        return ← kindOf component
    if iso.isAppOf ``Iso.trans && args.size ≥ 2 then
      let first := args[args.size - (if useInv then 1 else 2)]!
      let second := args[args.size - (if useInv then 2 else 1)]!
      if let some firstComponent ← isoComponent? first useInv then
        if let some secondComponent ← isoComponent? second useInv then
          return Kind.join (← kindOf firstComponent) (← kindOf secondComponent)
    if iso.isAppOf ``Bicategory.whiskerLeftIso && args.size > 0 then
      if let some component ← isoComponent? args[args.size - 1]! useInv then
        return ← kindOf component
    if iso.isAppOf ``Bicategory.whiskerRightIso && args.size ≥ 2 then
      if let some component ← isoComponent? args[args.size - 2]! useInv then
        return ← kindOf component
  let core := peelIso e
  if core.isAppOf ``CategoryTheory.Prod.mkHom then
    let args := core.getAppArgs
    if args.size ≥ 2 then
      return Kind.join (← kindOf args[args.size - 2]!)
        (← kindOf args[args.size - 1]!)
  if let some k := headKind core then return k
  if core.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 then
    -- `F.map₂ c` is constraint data exactly when `c` is
    return if (← kindOf (core.getArg! 11)) == .gen then .gen else .functor
  -- a reducible wrapper (`map₂Iso`, …) may hide a constraint; look once
  let core' ← whnfR core
  if core' != core then
    let core' := peelIso core'
    if let some k := headKind core' then return k
    if core'.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 then
      return if (← kindOf (core'.getArg! 11)) == .gen then .gen else .functor
  return .gen

/-! ### Expression plumbing, all of it instance-free

Everything below rebuilds terms out of the arguments of the term being rewritten. -/

/-- Flatten a `≫`-tree into its leaves.  Used for classification and measurement only. -/
partial def flattenComp (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    flattenComp (e.getArg! 5) ++ flattenComp (e.getArg! 6)
  else #[e]

/-- Flatten only the RIGHT-NESTED SPINE: `a ≫ (b ≫ c)` gives `#[a, b, c]`, but `(a ≫ b) ≫ c`
gives `#[a ≫ b, c]`.

This is what the traversal must use, and the difference is not cosmetic.  `goChain` walks the
chain by INDEX and reads the `k`-th tail off the expression with `nthTail`, so the factor list and
the expression's spine have to agree; with `flattenComp` a left-nested left operand contributes
two factors but no tail node, and the walk desynchronises ("chain too short").  A left-nested
operand is instead handed to `visitFactor`, which recurses into it — so nothing is lost except
runs that straddle the bracket, and `Category.assoc` is in `push_map2`'s simp set precisely so
that goals arrive right-nested. -/
partial def flattenSpine (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    #[e.getArg! 5] ++ flattenSpine (e.getArg! 6)
  else #[e]

/-- The source and target 1-cells of a 2-cell. -/
def endpoints (e : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  unless ty.isAppOfArity ``Quiver.Hom 4 do throwError "normalize: not a 2-cell:{indentExpr e}"
  return (ty.getArg! 2, ty.getArg! 3)

/-- Ambient hom-category data for a 2-cell, read from its type. -/
structure CatData where
  /-- Universe levels for `ty`. -/
  lvls : List Level
  /-- The hom-type `B`. -/
  ty : Expr
  /-- `CategoryStruct` instance for `ty`. -/
  csInst : Expr
  /-- Optional `Category` instance. -/
  catInst? : Option Expr
  deriving Inhabited

/-- Read ambient `CatData` from a 2-cell's type. -/
def catDataOfCell (cell : Expr) : MetaM CatData := do
  let ty ← whnfR (← instantiateMVars (← inferType cell))
  unless ty.isAppOfArity ``Quiver.Hom 4 do
    throwError "normalize: not a 2-cell:{indentExpr cell}"
  let H := ty.getArg! 0
  let qi := ty.getArg! 1
  if qi.isAppOfArity ``CategoryStruct.toQuiver 2 then
    if let .const _ lvls := qi.getAppFn then
      let cs := qi.getArg! 1
      let cat? := if cs.isAppOfArity ``Category.toCategoryStruct 2 then some (cs.getArg! 1)
        else none
      let cat? ← match cat? with
        | some c => pure (some c)
        | none => (do try pure (some (← synthInstance (← mkAppM ``Category #[H])))
                      catch _ => pure none)
      return { lvls := lvls, ty := H, csInst := cs, catInst? := cat? }
  -- fallback: synthesize
  let cs ← synthInstance (← mkAppM ``CategoryStruct #[H])
  let cat? ← (do try pure (some (← synthInstance (← mkAppM ``Category #[H]))) catch _ => pure none)
  let lvls := match (← inferType H) with
    | .sort (.succ l) => [.zero, l]
    | _ => [.zero, .zero]
  return { lvls := lvls, ty := H, csInst := cs, catInst? := cat? }

/-- `x ≫ y`, with the type, the instance and the universe levels taken from `cd`. -/
def mkComp (cd : CatData) (x y : Expr) : MetaM Expr := do
  let (a, b) ← endpoints x
  let (_, c) ← endpoints y
  return mkAppN (mkConst ``CategoryStruct.comp cd.lvls) #[cd.ty, cd.csInst, a, b, c, x, y]

/-- `𝟙 x`, built from `cd`. -/
def mkIdCell (cd : CatData) (x : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``CategoryStruct.id cd.lvls) #[cd.ty, cd.csInst, x]

/-- Right-nest a nonempty array of factors. -/
def nestComp (cd : CatData) (fs : Array Expr) : MetaM Expr := do
  if fs.isEmpty then throwError "normalize: empty chain"
  let mut acc := fs[fs.size - 1]!
  for i in [1:fs.size] do
    acc ← mkComp cd fs[fs.size - 1 - i]! acc
  return acc

/-- `shift p q s : p ≫ q ≫ s = (p ≫ q) ≫ s`, instantiated from `cd`. -/
def mkShift (cd : CatData) (p q s : Expr) : MetaM Expr := do
  let some cat := cd.catInst? | throwError "normalize: no `Category` instance for the chain"
  let (w, x) ← endpoints p
  let (_, y) ← endpoints q
  let (_, z) ← endpoints s
  return mkAppN (mkConst ``shift cd.lvls) #[cd.ty, cat, w, x, y, z, p, q, s]

/-- `congrArg (fun z => app[z at position i]) h`, every other argument reused verbatim. -/
def congrAt (app : Expr) (i : Nat) (h : Expr) : MetaM Expr := do
  let args := app.getAppArgs
  let f := app.getAppFn
  let ty ← inferType args[i]!
  let lam ← withLocalDeclD `z ty fun z => mkLambdaFVars #[z] (mkAppN f (args.set! i z))
  mkCongrArg lam h

/-- `Eq.trans`, tolerating `none` (= `rfl`) on either side. -/
def transOpt (h₁ h₂ : Option Expr) : MetaM (Option Expr) :=
  match h₁, h₂ with
  | none, h | h, none => pure h
  | some a, some b => some <$> mkAppM ``Eq.trans #[a, b]

/-- Given a candidate block, either a replacement with a proof that the block equals it, or
`none` (leave it alone and descend into it). -/
abbrev Handler := Expr → TacticM (Option (Expr × Expr))

/-- How the traversal chooses which runs to offer the handler.

* `.constraint` — only maximal runs of constraint factors, and only those containing a
  pseudofunctor constraint or an `eqToHom`.  This is what `canonicalize_blocks` wants.
* `.any` — every contiguous run of every length, longest first, regardless of classification.
  This is what `bicat_normalize using h` wants: the left-hand side of a hypothesis is an arbitrary
  composite and appears in the goal as a RUN of the right-nested `≫`-chain, not as a subterm — so
  matching it needs the re-association machinery (`reassoc`) that the run path already has, and
  `rw` cannot do it at all (`kabstract` matches only up to *reducible* transparency, which is
  exactly the failure `Bicat/Pi.lean`'s docstring records for `set`/`generalize`). -/
inductive RunMode where
  | constraint | any
  deriving BEq, Inhabited

/-- Traversal configuration: handler and run-selection mode. -/
structure Cfg where
  /-- Handler called on each candidate block. -/
  hb : Handler
  /-- Which runs to offer (`constraint` or `any`). -/
  mode : RunMode := .constraint

/-- Does the factor contain an `eqToHom` transport?  Such a factor is offered as a block even
when the run mentions no pseudofunctor, because two adjacent transports in a common whiskering
context are exactly the case that needs merging (see `bicat_merge`). -/
def hasEqToHom (e : Expr) : Bool :=
  (e.find? fun x => x.isConstOf ``eqToHom || x.isConstOf ``eqToIso).isSome

/-- Number of leaf 2-cells. -/
partial def cellSize (e : Expr) : Nat :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    cellSize (e.getArg! 5) + cellSize (e.getArg! 6)
  else if e.isAppOfArity ``Bicategory.whiskerLeft 9 then cellSize (e.getArg! 8)
  else if e.isAppOfArity ``Bicategory.whiskerRight 9 then cellSize (e.getArg! 7)
  else 1

/-! ### Traversal

`visit` walks a 2-cell, offering every maximal *constraint run* to a handler.  The handler either
supplies a replacement together with a proof, or declines — and a decline is what makes the
traversal descend through whiskerings and offer the bare core instead.  Traversal is
outside-in: a run is first offered with its whiskering context attached, and only when the
handler declines does it descend through the whiskering to offer the bare core. Both levels
are needed and neither subsumes the other: a run of constraint factors at different whisker
depths only groups as a whole, while two blocks under different whiskerings only group as
bare cores. -/

/-- Rebuild `app` with argument `i` replaced by `x`, and (if `pf?` is not `rfl`) the matching
`congrArg` proof. -/
def setArg (app : Expr) (i : Nat) (x : Expr) (pf? : Option Expr) : MetaM (Expr × Option Expr) := do
  match pf? with
  | none => return (app, none)
  | some pf => return (mkAppN app.getAppFn ((app.getAppArgs).set! i x), some (← congrAt app i pf))

mutual

/-- Re-associate a run out of the front of a right-nested chain:
`c₀ ≫ (c₁ ≫ (… ≫ tail))  =  (c₀ ≫ … ≫ cₖ) ≫ tail`.  `orig` is the chain as actually written. -/
partial def reassoc (cd : CatData) (run : Array Expr) (k : Nat) (orig tailOrig : Expr) :
    TacticM (Expr × Option Expr) := do
  if k + 1 == run.size then
    return (run[k]!, none)
  let origRest := orig.getArg! 6
  let (r', pf'?) ← reassoc cd run (k + 1) origRest tailOrig
  let inner ← mkComp cd r' tailOrig
  let (_mid, s1?) ← setArg orig 6 inner pf'?
  let s2 ← mkShift cd run[k]! r' tailOrig
  let out ← mkComp cd run[k]! r'
  return (out, ← transOpt s1? (some s2))

/-- Walk a 2-cell. -/
partial def visit (cfg : Cfg) (e : Expr) : TacticM (Expr × Option Expr) := do
  let e ← instantiateMVars e
  goChain cfg (flattenSpine e) 0 e

/-- Walk a single factor: descend through a whiskering, or through an inner chain. -/
partial def visitFactor (cfg : Cfg) (e : Expr) : TacticM (Expr × Option Expr) := do
  if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    let (i, pf?) ← visit cfg (e.getArg! 8)
    setArg e 8 i pf?
  else if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    let (i, pf?) ← visit cfg (e.getArg! 7)
    setArg e 7 i pf?
  else if e.isAppOfArity ``CategoryStruct.comp 7 then
    visit cfg e
  else
    return (e, none)

/-- Walk the suffix `fs[i:]` of a chain; `orig` is that suffix as actually written. -/
partial def goChain (cfg : Cfg) (fs : Array Expr) (i : Nat) (orig : Expr) :
    TacticM (Expr × Option Expr) := do
  let n := fs.size
  if i ≥ n then throwError "normalize: internal error, empty chain segment"
  let cd ← catDataOfCell fs[i]!
  -- which run lengths to offer, longest first
  let ends : Array Nat ←
    match cfg.mode with
    | .any => pure ((Array.range (n - i)).map (fun k => n - k))
    | .constraint => do
        let mut j := i
        let mut sawFunctor := false
        let mut stop := false
        while j < n && !stop do
          let k ← kindOf fs[j]!
          if k == .gen then stop := true
          else
            if k == .functor then sawFunctor := true
            if hasEqToHom fs[j]! then sawFunctor := true
            j := j + 1
        pure (if sawFunctor && j > i then #[j] else #[])
  for j in ends do
    let run := fs.extract i j
    if j == n then
      if let some (rep, hrep) ← cfg.hb orig then
        return (rep, some hrep)
    else
      let tailOrig := (← nthTail orig (j - i))
      let runExpr ← if run.size == 1 then pure run[0]! else nestComp cd run
      if let some (rep, hrep) ← cfg.hb runExpr then
        let (_, apf?) ← reassoc cd run 0 orig tailOrig
        let (tail, tpf?) ← goChain cfg fs j tailOrig
        let comp0 ← mkComp cd runExpr tailOrig
        let (mid, s1?) ← setArg comp0 5 rep (some hrep)
        let (newE, s2?) ← setArg mid 6 tail tpf?
        return (newE, ← transOpt apf? (← transOpt s1? s2?))
  -- decline: process this factor on its own, then the rest
  let (f', fpf?) ← visitFactor cfg fs[i]!
  if i + 1 == n then
    return (f', fpf?)
  let tailOrig := orig.getArg! 6
  let (tail, tpf?) ← goChain cfg fs (i + 1) tailOrig
  let (mid, s1?) ← setArg orig 5 f' fpf?
  let (newE, s2?) ← setArg mid 6 tail tpf?
  return (newE, ← transOpt s1? s2?)

/-- The `k`-th right tail of a `≫`-chain. -/
partial def nthTail (e : Expr) (k : Nat) : TacticM Expr := do
  if k == 0 then return e
  unless e.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "normalize: internal error, chain too short"
  nthTail (e.getArg! 6) (k - 1)

end

/-! ### The canonicaliser -/

/-- Run `k` with `backward.isDefEq.respectTransparency false`.

**Scoped, not leaked.**  `withOptions` applies for the duration of this tactic's own elaboration
and nothing the caller subsequently elaborates sees it — which is the design Mathlib uses when it
sets the same option with `set_option … in` on `normalize_naturality` in
`CategoryTheory/Bicategory/Coherence.lean`, rather than globally.

Why every entry point in this directory wants it: the option is the general cure for the class
`defeq_why` diagnoses as a transparency mismatch, and this directory's tactics are *made of*
`isDefEq` comparisons — block grouping, generator matching, run matching.  `functor_coherence`
already sets it internally, so before this the driver was inconsistent: one stage saw through a
`def`-synonym and the others did not.

It cannot affect soundness here.  Every rewrite this directory performs is discharged by a tactic
and the assembled term is type-checked against the goal before assignment, so a laxer `isDefEq`
can only cause a *candidate* to be tried, never a bad proof to be accepted. -/
def withRelaxedTransparency {α : Type} (k : TacticM α) : TacticM α :=
  withOptions (fun o => o.setBool `backward.isDefEq.respectTransparency false) k

/-- Run a tactic on a synthetic goal, returning the proof term or `none`. -/
def byTactic (tac : TSyntax `tactic) (ty : Expr) : TacticM (Option Expr) := do
  let s ← saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Tactic.run mv.mvarId! (evalTactic tac)
    unless gs.isEmpty do s.restore; return none
    let r ← instantiateMVars mv
    if r.hasSorry || r.hasExprMVar then s.restore; return none
    return some r
  catch _ => s.restore; return none

/-! #### The provers, and the direction this normalizer merges in

Mathlib's bicategory `simp` set drives towards a *split* normal form: `whiskerLeft_comp` and
`comp_whiskerRight` push `≫` outwards, and nothing pushes it back.  A cancellation step needs the
opposite: two cells in a common whiskering context have to MEET before they can cancel, so
`E ◁ γ ▷ F ≫ E ◁ γ⁻¹ ▷ F` has to become `E ◁ ((γ ≫ γ⁻¹) ▷ F)`.

This normalizer merges.  `bicat_merge` below is the merge direction of Mathlib's own two lemmas, and
it is what closes the transport case: two adjacent `eqToHom`s whiskered onto one cell meet, then
`eqToHom_trans` and `eqToHom_refl` collapse them.  No new lemma is needed for either.

MEASURED, and worth recording because it is a negative result about the merge lemmas:
`interchange` does NOT need any of this.  `E ◁ γ.hom ▷ F ≫ E ◁ γ.inv ▷ F = 𝟙 _` closes by
`interchange` alone, because `collect` records a layer's whiskering context as the interval data
`(pos, width)` and `cancel_block` takes the context back as its `A` and `Z` arguments — the pair
is cancelled *inside* the context and never has to be merged out of it.  So the "work on whole
layers" architecture does generalise, and the merge direction is needed only for cells that
`interchange` does not recognise as an inverse pair at all, `eqToHom` transports being the case in
point. -/

/-- Merge whiskerings and collapse `eqToHom` transports.  The reverse direction of Mathlib's
`whiskerLeft_comp` / `comp_whiskerRight`. -/
syntax "bicat_merge" : tactic

macro_rules
  | `(tactic| bicat_merge) =>
    `(tactic| simp only [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
        eqToHom_trans, eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
        Category.comp_id, Category.id_comp])

/-- Prove an equation of constraint cells.  `bicategory` is tried first because it is cheapest;
`functor_coherence` is the one that can see through a pseudofunctor; `bicat_merge` catches the
`eqToHom` transports that neither of the other two recognises. -/
def proveConstraintEq (ty : Expr) : TacticM (Option Expr) := do
  if let some p ← byTactic (← `(tactic| bicategory)) ty then return some p
  if let some p ← byTactic (← `(tactic| functor_coherence)) ty then return some p
  byTactic (← `(tactic| bicat_merge)) ty

/-! ### Canonicalization

Collects maximal constraint blocks (and one-generator functor blocks) by endpoint,
chooses representatives, and rewrites each block to its representative via
`proveConstraintEq`. -/

/-- One candidate constraint block with endpoints and size. -/
structure Cand where
  /-- Source 1-cell of the block. -/
  src : Expr
  /-- Target 1-cell of the block. -/
  tgt : Expr
  /-- The 2-cell block itself. -/
  block : Expr
  /-- Number of leaf cells. -/
  size : Nat
  deriving Inhabited

/-- Collect every constraint block of both sides, at both grouping levels. -/
def collectBlocks (lhs rhs : Expr) : TacticM (Array Cand) := do
  let r ← IO.mkRef (#[] : Array Cand)
  let hb : Handler := fun b => do
    let (s, t) ← endpoints b
    r.modify (·.push { src := s, tgt := t, block := b, size := cellSize b })
    return none
  let _ ← visit { hb := hb } lhs
  let _ ← visit { hb := hb } rhs
  r.get

/-- A run is a functor-generator block when it contains exactly one genuine
2-cell generator together with at least one pseudofunctor constraint.  Such
blocks are the natural next unit above pure constraint blocks: two spellings
of pseudofunctor naturality generally differ by a constraint sandwich around
the same mapped generator. -/
def isFunctorGeneratorBlock (b : Expr) : MetaM Bool := do
  let mut generators := 0
  let mut functors := 0
  let fs := flattenComp b
  for f in fs do
    match ← kindOf f with
    | .gen => generators := generators + 1
    | .functor => functors := functors + 1
    | .bicat => pure ()
  return fs.size ≥ 2 && generators == 1 && functors ≥ 1

/-- Collect every contiguous one-generator functor block.  `RunMode.any`
enumerates the overlapping candidates; the handler deliberately declines all
of them so traversal remains observational. -/
def collectFunctorGeneratorBlocks (lhs rhs : Expr) : TacticM (Array Cand) := do
  let r ← IO.mkRef (#[] : Array Cand)
  let hb : Handler := fun b => do
    if ← isFunctorGeneratorBlock b then
      let (s, t) ← endpoints b
      r.modify (·.push { src := s, tgt := t, block := b, size := cellSize b })
    return none
  let _ ← visit { hb := hb, mode := .any } lhs
  let _ ← visit { hb := hb, mode := .any } rhs
  r.get

/-- Group the candidates by endpoints (up to `isDefEq`) and pick a representative for each group:
the identity when the endpoints coincide, otherwise the smallest member. -/
def chooseReps (cands : Array Cand) : TacticM (Array (Expr × Expr × Expr)) := do
  let mut groups : Array (Expr × Expr × Array Cand) := #[]
  for c in cands do
    let mut placed := false
    for gi in [0:groups.size] do
      if !placed then
        let (s, t, ms) := groups[gi]!
        if (← withNewMCtxDepth (isDefEq s c.src)) && (← withNewMCtxDepth (isDefEq t c.tgt)) then
          groups := groups.set! gi (s, t, ms.push c); placed := true
    unless placed do groups := groups.push (c.src, c.tgt, #[c])
  let mut out := #[]
  for (s, t, ms) in groups do
    if s == t then
      let cd ← catDataOfCell ms[0]!.block
      out := out.push (s, t, ← mkIdCell cd s)
    else if ms.size ≥ 2 then
      let mut best := ms[0]!
      for m in ms do if m.size < best.size then best := m
      out := out.push (s, t, best.block)
  return out

/-- Rewrite every constraint block to its group's representative, each step discharged by
`functor_coherence`.  Returns the two new sides and their proofs. -/
def canonicalize (lhs rhs : Expr) :
    TacticM ((Expr × Option Expr) × (Expr × Option Expr)) := do
  let reps ← chooseReps (← collectBlocks lhs rhs)
  -- one `functor_coherence` call per distinct block, memoised
  let results ← IO.mkRef (#[] : Array (Expr × Option (Expr × Expr)))
  let handler : Handler := fun b => do
    for (k, v) in ← results.get do
      if k == b then return v
    let (s, t) ← endpoints b
    let mut ans : Option (Expr × Expr) := none
    for (rs, rt, rep) in reps do
      if ans.isNone && rep != b then
        if (← withNewMCtxDepth (isDefEq rs s)) && (← withNewMCtxDepth (isDefEq rt t)) then
          if let some pf ← proveConstraintEq (← mkEq b rep) then
            ans := some (rep, pf)
    results.modify (·.push (b, ans))
    return ans
  let l ← visit { hb := handler } lhs
  let r ← visit { hb := handler } rhs
  return (l, r)

/-- Canonicalize constraint sandwiches containing one genuine generator.
This complements `canonicalize`: the latter intentionally stops at every
generator, whereas pseudofunctor naturality laws move constraints across a
single mapped cell. -/
def canonicalizeFunctorGenerators (lhs rhs : Expr) :
    TacticM ((Expr × Option Expr) × (Expr × Option Expr)) := do
  let cands ← collectFunctorGeneratorBlocks lhs rhs
  let reps ← chooseReps cands
  logInfo m!"canonicalize_functor_generators: {cands.size} candidates, {reps.size} endpoint groups"
  let results ← IO.mkRef (#[] : Array (Expr × Option (Expr × Expr)))
  let attempts ← IO.mkRef 0
  let handler : Handler := fun b => do
    unless ← isFunctorGeneratorBlock b do return none
    for (k, v) in ← results.get do
      if k == b then return v
    let (s, t) ← endpoints b
    let mut ans : Option (Expr × Expr) := none
    for (rs, rt, rep) in reps do
      if ans.isNone && rep != b then
        if (← withNewMCtxDepth (isDefEq rs s)) &&
            (← withNewMCtxDepth (isDefEq rt t)) then
          attempts.modify (· + 1)
          if let some pf ← proveConstraintEq (← mkEq b rep) then
            ans := some (rep, pf)
    results.modify (·.push (b, ans))
    return ans
  let l ← visit { hb := handler, mode := .any } lhs
  let r ← visit { hb := handler, mode := .any } rhs
  logInfo m!"canonicalize_functor_generators: {← attempts.get} coherence attempts"
  return (l, r)

/-- **Canonicalise the constraint blocks of the goal.**  Every maximal run of bicategory- and
pseudofunctor-constraint cells is rewritten to the representative of its endpoint class, each
rewrite discharged by `functor_coherence`.  The goal is left in the same equivalence class — no
step is ever assumed — but the two sides now spell each constraint cell the same way, which is
what `interchange` needs in order to count generators. -/
elab "canonicalize_blocks" : tactic => withRelaxedTransparency <| withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "canonicalize_blocks: goal is not an equation of 2-cells"
  let ((lhs', lpf?), (rhs', rpf?)) ← canonicalize lhs rhs
  if lpf?.isNone && rpf?.isNone then
    throwError "canonicalize_blocks: no constraint block could be canonicalised"
  let newTy ← mkEq lhs' rhs'
  let nmv ← mkFreshExprSyntheticOpaqueMVar newTy
  let lpf ← match lpf? with | some p => pure p | none => mkEqRefl lhs
  let rpf ← match rpf? with | some p => pure p | none => mkEqRefl rhs
  let final ← mkAppM ``Eq.trans #[lpf, ← mkAppM ``Eq.trans #[nmv, ← mkAppM ``Eq.symm #[rpf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError "canonicalize_blocks: internal error, constructed proof has the wrong type"
  goal.assign final
  replaceMainGoal [nmv.mvarId!]

/-- Canonicalise pseudofunctor-constraint sandwiches around one genuine
generator.  Each replacement is proved by the same coherence kernel used by
`canonicalize_blocks`; this tactic merely admits the one-generator runs that
the pure constraint pass must reject. -/
elab "canonicalize_functor_generators" : tactic =>
    withRelaxedTransparency <| withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "canonicalize_functor_generators: goal is not an equation of 2-cells"
  let ((lhs', lpf?), (rhs', rpf?)) ← canonicalizeFunctorGenerators lhs rhs
  if lpf?.isNone && rpf?.isNone then
    throwError "canonicalize_functor_generators: no one-generator block could be \
      canonicalised"
  let newTy ← mkEq lhs' rhs'
  let nmv ← mkFreshExprSyntheticOpaqueMVar newTy
  let lpf ← match lpf? with | some p => pure p | none => mkEqRefl lhs
  let rpf ← match rpf? with | some p => pure p | none => mkEqRefl rhs
  let final ← mkAppM ``Eq.trans
    #[lpf, ← mkAppM ``Eq.trans #[nmv, ← mkAppM ``Eq.symm #[rpf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError "canonicalize_functor_generators: internal error, constructed proof has \
      the wrong type"
  goal.assign final
  replaceMainGoal [nmv.mvarId!]

end CategoryTheory.Normalize

end
