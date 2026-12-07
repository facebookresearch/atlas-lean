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

public import MathlibExt.CategoryTheory.Bicategory.Normalize.Prove

public meta section


/-!
# Normalize.Using — generator-equation normalizer

Rewrites a contiguous run of a right-nested `≫`-chain in a 2-cell goal using
a supplied generator equation `h : A = B`. Lifts along `map₂` and fixed
whiskering contexts to depth two, strips invertible conjugation, and closes
the endpoint bridge with normalized coherence.

Public API: `bicat_normalize using h`, `bicat_normalize? using`,
`using_audit`, `using_transport_audit`, `bicat_rewrite_exact`. Diagnostic
tactics report lifted forms, match evidence, and transport audit without
affecting the proof state.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

universe v u

/-! ### Moving an invertible factor across the equation

`cancel_epi` / `cancel_mono`, done from the hypothesis side and without `rw`. -/

/-- From `p ≫ x = y` and a left inverse `q` for `p`, conclude `x = q ≫ y`. -/
theorem strip_left {C : Type u} [Category.{v} C] {W X Y : C} (p : W ⟶ X)
    (q : X ⟶ W) (hpq : q ≫ p = 𝟙 X) {x : X ⟶ Y} {y : W ⟶ Y}
    (pf : p ≫ x = y) : x = q ≫ y := by
  rw [← pf, ← Category.assoc, hpq, Category.id_comp]

/-- From `x ≫ p = y` and a right inverse `q` for `p`, conclude `x = y ≫ q`. -/
theorem strip_right {C : Type u} [Category.{v} C] {W X Y : C} (p : X ⟶ Y)
    (q : Y ⟶ X) (hpq : p ≫ q = 𝟙 X) {x : W ⟶ X} {y : W ⟶ Y}
    (pf : x ≫ p = y) : x = y ≫ q := by
  rw [← pf, Category.assoc, hpq, Category.comp_id]

/-- The structural inverse of a cell built from `Iso.hom` / `Iso.inv`,
identities, whiskerings, `map₂` and `≫`. Returns `none` for anything else —
a generator has no inverse the term exhibits. -/
partial def invertCell (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``Iso.hom 5 then
    return some (mkAppN (mkConst ``Iso.inv e.getAppFn.constLevels!) e.getAppArgs)
  if e.isAppOfArity ``Iso.inv 5 then
    return some (mkAppN (mkConst ``Iso.hom e.getAppFn.constLevels!) e.getAppArgs)
  if e.isAppOfArity ``CategoryStruct.id 3 then
    return some e
  if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    let some i ← invertCell (e.getArg! 8) | return none
    return some
      (mkAppN e.getAppFn
        ((e.getAppArgs.set! 8 i).set! 6 (e.getArg! 7) |>.set! 7 (e.getArg! 6)))
  if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    let some i ← invertCell (e.getArg! 7) | return none
    return some
      (mkAppN e.getAppFn
        ((e.getAppArgs.set! 7 i).set! 5 (e.getArg! 6) |>.set! 6 (e.getArg! 5)))
  if e.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 then
    let some i ← invertCell (e.getArg! 11) | return none
    let base := mkAppN e.getAppFn (e.getAppArgs.extract 0 7)
    return some (← mkAppM' base #[i])
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    let some i₁ ← invertCell (e.getArg! 5) | return none
    let some i₂ ← invertCell (e.getArg! 6) | return none
    return some (← mkAppM ``CategoryStruct.comp #[i₂, i₁])
  return none

/-- `pf : A = B` with `A = p ≫ A'` and `p` invertible ↦ `A' = p⁻¹ ≫ B`. -/
def stripLeftOnce (pf : Expr) : TacticM (Option Expr) := do
  let some (_, a, _) :=
    (← whnfR (← instantiateMVars (← inferType pf))).eq? | return none
  unless a.isAppOfArity ``CategoryStruct.comp 7 do
    return none
  let p := a.getArg! 5
  let some q ← invertCell p | return none
  let want ← mkEq (← mkAppM ``CategoryStruct.comp #[q, p])
    (← mkAppM ``CategoryStruct.id #[(← endpoints p).2])
  let some hpq ←
    byTactic (← `(tactic| first | (bicategory; done) | interchange')) want
    | return none
  observing? (mkAppM ``strip_left #[p, q, hpq, pf])

/-- For a two-factor chain `A = A' ≫ p` with `p` invertible, transform
`pf : A = B` to `A' = B ≫ p⁻¹`. -/
def stripRightOnce (pf : Expr) : TacticM (Option Expr) := do
  let some (_, a, _) :=
    (← whnfR (← instantiateMVars (← inferType pf))).eq? | return none
  unless a.isAppOfArity ``CategoryStruct.comp 7 do
    return none
  let fs := flattenSpine a
  if fs.size != 2 then
    return none
  let p := fs[1]!
  let some q ← invertCell p | return none
  let want ← mkEq (← mkAppM ``CategoryStruct.comp #[p, q])
    (← mkAppM ``CategoryStruct.id #[(← endpoints p).1])
  let some hpq ←
    byTactic (← `(tactic| first | (bicategory; done) | interchange')) want
    | return none
  observing? (mkAppM ``strip_right #[p, q, hpq, pf])

/-- `pf`, and everything reachable from it by moving up to `fuel` invertible
factors off the front (and, when the left-hand side is a two-factor chain,
off the back) of its left-hand side. -/
partial def stripVariants (pf : Expr) (fuel : Nat) :
    TacticM (Array Expr) := do
  if fuel == 0 then
    return #[pf]
  let mut out := #[pf]
  if let some p' ← stripLeftOnce pf then
    out := out ++ (← stripVariants p' (fuel - 1))
  if let some p' ← stripRightOnce pf then
    out := out ++ (← stripVariants p' (fuel - 1))
  return out

/-- Rewrite a contiguous generator-layer run using `pf`, lifting the equation
through the unchanged left and right strand words. Unlike the ordinary
category-chain matcher below, this works when coherence cells occur between
the generators of the run: it uses the interchange engine's pinned slot
construction, so every rebracketing is proved by `bicategory` and the final
term is checked against the original side. -/
private def rewriteLayerRun (side a _b pf : Expr)
    (notes? : Option (IO.Ref (Array MessageData)) := none)
    (bridge : Expr → TacticM Expr := Interchange.byBicategory) :
    TacticM (Option (Expr × Expr)) := do
  let some sideTy ← Interchange.homApp side | return none
  let some hypTy ← Interchange.homApp a | return none
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (sideTy.getArg! 2)
      a0 := (← Interchange.homObjs (sideTy.getArg! 2)).1
      wStart := sideTy.getArg! 2
      wStop := sideTy.getArg! 3 }
  let items ← Interchange.collect side #[] #[]
  let hypItems ← Interchange.collect a #[] #[]
  if hypItems.isEmpty || hypItems.size > items.size then
    return none
  let (words, _) ← Interchange.simulate C.w0 items
  let hypWord := Interchange.flatten1 (hypTy.getArg! 2)
  -- A failed route is normally run below a saved elaborator state, so
  -- ordinary `logInfo` messages disappear when that state is restored.
  -- Retain just the closest layer-run failure in an `IO.Ref`; the opt-in
  -- `...?` tactics print it after the search has finished.
  let mut bestScore := 0
  let mut bestFailure : Option MessageData := none
  for i in [0:items.size - hypItems.size + 1] do
    let first := items[i]!
    let hypFirst := hypItems[0]!
    if first.pos < hypFirst.pos then
      continue
    let offset := first.pos - hypFirst.pos
    let mut runMatches := true
    let mut score := 0
    let mut firstFailure : Option MessageData := none
    for j in [0:hypItems.size] do
      let x := items[i + j]!
      let y := hypItems[j]!
      let genOk ← Interchange.sameGen x y
      let shapeOk :=
        x.pos == y.pos + offset && x.srcW == y.srcW && x.tgtW == y.tgtW
      if shapeOk && genOk then
        score := score + 1
      else
        if firstFailure.isNone then
          firstFailure := some m!"item {j} mismatch \
            (shape={shapeOk}, generator={genOk})\n  goal: {x.gen}\n  \
            hypothesis: {y.gen}"
        runMatches := false
    unless runMatches do
      if score >= bestScore then
        bestScore := score
        bestFailure := some m!"start {i}, offset {offset}: \
          {firstFailure.getD m!"item mismatch"}"
      continue
    let word := words[i]!
    if offset + hypWord.size > word.size then
      if hypItems.size >= bestScore then
        bestScore := hypItems.size
        bestFailure := some m!"start {i}, offset {offset}: \
          ambient strand word is too short"
      continue
    for j in [0:hypWord.size] do
      if runMatches then
        let wordOk ←
          withNewMCtxDepth (isDefEq word[offset + j]! hypWord[j]!)
        unless wordOk do
          bestScore := hypItems.size
          bestFailure := some m!"start {i}, offset {offset}: \
            ambient strand {j} mismatch\n  goal: {word[offset + j]!}\n  \
            hypothesis: {hypWord[j]!}"
          runMatches := false
    unless runMatches do
      continue
    let objs ← Interchange.objsOf word C.a0
    let L ← Interchange.nest (word.extract 0 offset) objs[offset]!
    let R ← Interchange.nest
      (word.extract (offset + hypWord.size) word.size)
      objs[offset + hypWord.size]!
    let cellTy ← inferType a
    let ctx ← withLocalDeclD `z cellTy fun z => do
      let zr ← mkAppM ``Bicategory.whiskerRight #[z, R]
      let lzr ← mkAppM ``Bicategory.whiskerLeft #[L, zr]
      mkLambdaFVars #[z] lzr
    let rwPf ← mkCongrArg ctx pf
    let runItems := items.extract i (i + hypItems.size)
    let (_, afterRun) ← Interchange.simulate word runItems
    try
      let (side', sidePf) ← Interchange.slotStep C side (← mkEqRefl side)
        (items.extract 0 i)
        (items.extract (i + hypItems.size) items.size)
        afterRun rwPf bridge
      return some (side', sidePf)
    catch ex =>
      bestScore := hypItems.size + hypWord.size
      bestFailure := some m!"start {i}, offset {offset}: \
        exact replay failed: {ex.toMessageData}"
      pure ()
  if let some notes := notes? then
    if let some failure := bestFailure then
      notes.modify
        (·.push m!"layer run {hypItems.size}/{items.size}, \
          closest score {bestScore}: {failure}")
  return none

/-- Given `pf : A = B`, replace one matching factor or contiguous run of
2-cells by `B`. The search tries definitional equality and coherence, with a
generator-layer replay fallback. Returns `true` if the goal changed. -/
def rewriteByEq (pf : Expr) (transport : Bool := false)
    (notes? : Option (IO.Ref (Array MessageData)) := none)
    (bridge : Expr → TacticM Expr := Interchange.byBicategory) :
    TacticM Bool :=
    withRelaxedTransparency <| withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "bicat_normalize using: goal is not an equation of 2-cells"
  let some (_, a, b) := (← whnfR (← instantiateMVars (← inferType pf))).eq?
    | throwError "bicat_normalize using: the hypothesis is not an equation"
  if a == b then
    return false
  let used ← IO.mkRef false
  let coh ← if transport then
    `(tactic| first | (bicategory; done) | (interchange_transport; done))
  else
    `(tactic| first | (bicategory; done) | interchange')
  let hb : Handler := fun run => do
    if ← used.get then
      return none
    -- Compare the inferred 2-cell types before trying the coherence fallback.
    unless ← withNewMCtxDepth (isDefEq (← inferType run) (← inferType a)) do
      return none
    if (← withNewMCtxDepth (isDefEq run a)) then
      used.set true
      return some (b, pf)
    -- the hypothesis need only match the run UP TO COHERENCE. Without this
    -- the matcher is defeated by an associator the goal happens to bracket
    -- differently from the hypothesis.
    if let some q ← byTactic coh (← mkEq run a) then
      used.set true
      return some (b, ← mkAppM ``Eq.trans #[q, pf])
    return none
  let cfg : Cfg := { hb := hb, mode := .any }
  let (lhs', lpf?) ← visit cfg lhs
  let (rhs', rpf?) ← visit cfg rhs
  let mut lhs' := lhs'
  let mut rhs' := rhs'
  let mut lpf? := lpf?
  let mut rpf? := rpf?
  if lpf?.isNone && rpf?.isNone then
    if let some (x, p) ← rewriteLayerRun lhs a b pf notes? bridge then
      lhs' := x
      lpf? := some p
    else if let some (x, p) ← rewriteLayerRun rhs a b pf notes? bridge then
      rhs' := x
      rpf? := some p
    else
      return false
  let newTy ← mkEq lhs' rhs'
  let nmv ← mkFreshExprSyntheticOpaqueMVar newTy
  let lpf ← match lpf? with | some p => pure p | none => mkEqRefl lhs
  let rpf ← match rpf? with | some p => pure p | none => mkEqRefl rhs
  let final ←
    mkAppM ``Eq.trans #[lpf, ← mkAppM ``Eq.trans #[nmv, ← mkAppM ``Eq.symm #[rpf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError
      "bicat_normalize using: internal error, constructed proof has the wrong type"
  goal.assign final
  replaceMainGoal [nmv.mvarId!]
  return true

/-! ### Lifting an equation through `map₂` and whiskering contexts -/

/-- A unary context in which an equation of 2-cells may be lifted. `extra` is
applied after the cell argument; this is needed for right whiskering, whose
fixed one-cell is its final argument. -/
private structure LiftHead where
  fn : Expr
  inputTy? : Option Expr := none
  extra : Array Expr := #[]

private def LiftHead.same (a b : LiftHead) : Bool :=
  a.fn == b.fn && a.extra.size == b.extra.size &&
    (List.range a.extra.size).all fun i => a.extra[i]! == b.extra[i]!

/-- Every pseudofunctor-map and fixed left/right whiskering context occurring
in `e`, deduplicated by its fixed data. Naturality equations in real
tricategorical pastings are commonly nested under two such whiskers before
they occur as a contiguous run. -/
private def liftHeads (e : Expr) : MetaM (Array LiftHead) := do
  let r ← IO.mkRef (#[] : Array LiftHead)
  let add (h : LiftHead) := do
    unless (← r.get).any (·.same h) do r.modify (·.push h)
  e.forEach fun x => do
    if x.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 then
      let args := x.getAppArgs
      let base := mkAppN x.getAppFn (args.extract 0 7)
      add { fn := base }
    else if x.isAppOfArity ``CategoryTheory.Bicategory.whiskerLeft 9 then
      -- `@whiskerLeft B inst a b c f _ _ η`: fix through `f`; infer endpoints
      let args := x.getAppArgs
      let base := mkAppN x.getAppFn (args.extract 0 6)
      add { fn := base, inputTy? := some (← inferType args[8]!) }
    else if x.isAppOfArity ``CategoryTheory.Bicategory.whiskerRight 9 then
      -- `@whiskerRight B inst a b c _ _ η h`: fix through `c`, then apply cell
      -- and `h`.
      let args := x.getAppArgs
      let base := mkAppN x.getAppFn (args.extract 0 5)
      add { fn := base, inputTy? := some (← inferType args[7]!),
            extra := #[args[8]!] }
  r.get

/-- `pf : A = B` lifted through one unary 2-cell context, or `none` when the
context does not accept the type of `A`. -/
private def liftAlong (head : LiftHead) (pf : Expr) : MetaM (Option Expr) := do
  let some (ty, a, _) := (← whnfR (← instantiateMVars (← inferType pf))).eq?
    | return none
  if let some inputTy := head.inputTy? then
    unless ← withNewMCtxDepth (isDefEq ty inputTy) do return none
  try
    let lam ← withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (← mkAppM' head.fn (#[x] ++ head.extra))
    -- typecheck the head before committing
    let _ ← inferType (lam.beta #[a])
    return some (← mkCongrArg lam pf)
  catch _ => return none

/-- `pf`, together with its liftings along every pseudofunctor and fixed
whiskering context in the goal, to depth 2. -/
def liftedForms (goalExpr : Expr) (pf : Expr) : TacticM (Array Expr) := do
  let heads ← liftHeads goalExpr
  let mut out := #[pf]
  let mut layer := #[pf]
  for _ in [0:2] do
    let mut next := #[]
    for p in layer do
      for h in heads do
        if let some q ← liftAlong h p then next := next.push q
    out := out ++ next
    layer := next
  return out

/-- **Close a goal that follows from `h` together with coherence, interchange
and coherence through a pseudofunctor.**

`h` is lifted along the pseudofunctors occurring in the goal, both it and
the goal are put in a common alphabet by `push_map2`, the lifted hypothesis
is matched against a contiguous run of the goal and substituted, and the
residue is handed to the ordinary stages.

`bicat_normalize using h [l₁, …]` passes the extra lemmas to `push_map2`,
exactly as `bicat_normalize [l₁, …]` does. -/
syntax "bicat_normalize" " using " term
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Transport-tolerant, opt-in variant. Only the search census omits equality
transports; matching, substitution, replay, and final kernel checking still use
original expressions. -/
syntax "bicat_normalize_transport" " using " term
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `bicat_normalize using h`, reporting the route that worked. -/
syntax "bicat_normalize?" " using " term
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Rewrite one occurrence using `h`, with same lifting, constraint stripping
and `push_map2` support as `bicat_normalize using h`, but leave structural
residue as new goal. Compositional form for pastings needing several
independent laws: `bicat_rewrite using h₁`, then `bicat_rewrite using h₂`,
finish with `bicat_normalize using h₃` (or `bicat_decide`). -/
syntax "bicat_rewrite" " using " term
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `bicat_rewrite using h`, reporting successful route or closest failed
generator-layer match. Diagnostics survive saved-state rollback used by
route search. -/
syntax "bicat_rewrite?" " using " term
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Unambiguous endpoint-normalization form. `normalizing` delimiter prevents
Lean's term parser from consuming bracketed lemma list as application of hypothesis. -/
syntax "bicat_rewrite" " using " term " normalizing "
  "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
/-- `bicat_rewrite? using h normalizing [lemmas]` — diagnostic variant of
`bicat_rewrite … normalizing […]` that reports the winning route or closest
failed generator match while the file's syntax makes `term,*` vs `simpLemma,*`
position unambiguous. -/
syntax "bicat_rewrite?" " using " term " normalizing "
  "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- Direct generator-run replay for equation already prepared in goal's alphabet.
Skips lifting, inversion, constraint stripping, and `push_map2` route search. -/
syntax "bicat_rewrite_exact" " using " term " normalizing " "["
  Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- Re-tag parsed `term,*` list as `simpLemma,*`. Optional-group position in
this file's syntax makes antiquotation default to `term`; underlying `Syntax`
is same. -/
private def coeLemmas (ls : Syntax.TSepArray `term ",") :
    Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  ls.getElems.map fun x => ⟨x.raw⟩

private def endpointBridge
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Expr → TacticM Expr) := do
  if extra.isEmpty then return Interchange.byBicategory
  -- Use two distinct simplifier passes. In first there are deliberately no
  -- endpoint rules, so every already-elaborated `⊗≫` filler is removed without
  -- rebuilding its typeclass. Only then may second pass rewrite endpoint aliases
  -- safely.
  let bridgeUnfold ← `(tactic|
    simp only [bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
      BicategoricalCoherence.right'_iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv])
  let bridgeEndpoints ← `(tactic| simp only [$extra,*])
  let bridgeCoherence ← `(tactic| bicategory)
  return fun ty => do
    let mv ← mkFreshExprSyntheticOpaqueMVar ty
    let unfoldedGoals ← Tactic.run mv.mvarId! (evalTactic bridgeUnfold)
    let mut endpointGoals := #[]
    for g in unfoldedGoals do
      endpointGoals := endpointGoals ++ (← Tactic.run g (evalTactic bridgeEndpoints))
    for g in endpointGoals do
      let simplifiedTy ← g.getType
      let remaining ←
        try Tactic.run g (evalTactic bridgeCoherence)
        catch ex => throwError
          "bicat_normalize using: endpoint-normalized coherence bridge failed\n\
          simplified goal: {simplifiedTy}\n{ex.toMessageData}"
      unless remaining.isEmpty do
        throwError
          "bicat_normalize using: endpoint-normalized coherence bridge left \
          goals open\nsimplified goal: {simplifiedTy}"
    instantiateMVars mv

private def usingCore (ht : Term)
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (verbose : Bool := false) (transport : Bool := false)
    (closeGoal : Bool := true) :
    TacticM (Option String) :=
    withRelaxedTransparency <| withMainContext do
  let pf0 ← Term.elabTerm ht none
  Term.synthesizeSyntheticMVarsNoPostponing
  let pf0 ← instantiateMVars pf0
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let cands ← liftedForms tgt pf0
  let pushed ← `(tactic| push_map2 [$extra,*])
  -- HYGIENE TRAP: `hUsing` written inside quotation acquires macro scopes and
  -- does NOT resolve to hypothesis introduced by `MVarId.assert` below, so
  -- `simp … at hUsing` fails with "unknown identifier", whole route caught by
  -- surrounding `try`, and tactic reports "nothing matched" — total failure with
  -- no hint of cause. Splicing an `mkIdent` is what makes it refer to real
  -- hypothesis.
  let pushedAt ← `(tactic| push_map2 [$extra,*] at $(mkIdent `hUsing):ident)
  let bridge ← endpointBridge extra
  let decide ← if transport then
    `(tactic| first
        | (bicategory; done)
        | (functor_coherence; done)
        | (interchange_transport; done))
  else
    `(tactic| bicat_decide)
  -- Store failed-match diagnostics outside the saved tactic state so they
  -- remain available after backtracking restores the goal and message log.
  let notes ← IO.mkRef (#[] : Array MessageData)
  -- Two routes. "direct" substitutes lifted hypothesis into goal as written;
  -- enough when two already share alphabet. "push_map2 first" normalises GOAL
  -- and HYPOTHESIS with same simp set before matching, which is what
  -- `Whiskering.lean` shapes need: there lifted hypothesis only lines up with
  -- goal once `map₂` has been distributed over `≫` and whiskerings on both.
  for (routeName, normaliseFirst) in
      [("direct", false), ("push_map2 first", true)] do
    for i in [0:cands.size] do
      for (orient, flip) in [("→", false), ("←", true)] do
        let s ← saveState
        let ok ←
          try
            let mut p := cands[i]!
            if normaliseFirst then
              -- `simp only` THROWS when it makes no progress; hypothesis that
              -- needs no distribution must not kill route
              try evalTactic pushed catch _ => pure ()
              let g ← getMainGoal
              let g₁ ← g.assert `hUsing (← inferType p) p
              let (_, g₂) ← g₁.intro1P
              replaceMainGoal [g₂]
              try evalTactic pushedAt catch _ => pure ()
              p ← withMainContext do
                let some d := (← getLCtx).findFromUserName? `hUsing
                  | throwError
                      "bicat_normalize using: lost the asserted hypothesis"
                pure (mkFVar d.fvarId)
            -- everything below must run in CURRENT context: `p` is now local
            -- hypothesis that `usingCore`'s entry context does not contain, and
            -- `inferType` on it outside `withMainContext` fails with unknown
            -- free variable
            withMainContext do
              let p2 ← if flip then mkAppM ``Eq.symm #[p] else pure p
              -- hypothesis typically CONJUGATED by invertible constraint cells
              -- rather than occurring verbatim, so try it with up to two moved
              -- across
              let mut done := false
              for v in ← stripVariants p2 2 do
                if !done then
                  let s2 ← saveState
                  if ← rewriteByEq v transport
                      (if verbose then some notes else none) bridge then
                    if closeGoal then
                      evalTactic decide
                      if (← getUnsolvedGoals).isEmpty then
                        done := true
                      else s2.restore
                    else
                      done := true
                  else s2.restore
              pure done
          catch ex => do
            notes.modify (·.push m!"{routeName} / lift #{i} / {orient} threw: \
              {ex.toMessageData}")
            pure false
        if ok then return some s!"{routeName}, lift #{i}, {orient}"
        s.restore
  if verbose then
    for n in ← notes.get do logInfo n
  return none

/-- Diagnostic companion to `bicat_normalize using`. Prints, for CURRENT goal,
every lifted and stripped form of hypothesis and whether each matches
contiguous run of goal. Run after whatever `simp only` site needs, and after
`push_map2`, to see exactly which variant expected to fire — or that none is,
which is useful answer. -/
elab "using_audit " h:term : tactic => withMainContext do
  let pf0 ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let pf0 ← instantiateMVars pf0
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let cands ← liftedForms tgt pf0
  logInfo m!"using_audit: {cands.size} lifted form(s)"
  for i in [0:cands.size] do
    let vs ← stripVariants cands[i]! 2
    logInfo m!"lift #{i}: {vs.size} strip variant(s)"
    for v in vs do
      let ty ← instantiateMVars (← inferType v)
      let matched ← withoutModifyingState (rewriteByEq v) <|> pure false
      let closes ←
        if matched then
          withoutModifyingState (do
            let _ ← rewriteByEq v
            try
              evalTactic (← `(tactic| bicat_decide))
              pure (← getUnsolvedGoals).isEmpty
            catch _ => pure false) <|> pure false
        else pure false
      logInfo m!"  match={matched} closes={closes}  {ty}"
      if matched && !closes then
        withoutModifyingState (do
          let _ ← rewriteByEq v
          logInfo m!"  RESIDUE:\
            {indentExpr (← instantiateMVars (← (← getMainGoal).getType))}")

/-- Diagnostic `using_transport_audit h` enumerates lifted transport forms for
hypothesis `h` and reports whether each matches the current goal's sides and
whether `bicat_decide` / `interchange_transport` would close the residue. -/
elab "using_transport_audit " h:term : tactic => withMainContext do
  let pf0 ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let pf0 ← instantiateMVars pf0
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let cands ← liftedForms tgt pf0
  logInfo m!"using_transport_audit: {cands.size} lifted form(s)"
  for i in [0:cands.size] do
    let vs ← stripVariants cands[i]! 2
    for v in vs do
      let matched ← withoutModifyingState (rewriteByEq v true) <|> pure false
      let closes ←
        if matched then
          withoutModifyingState (do
            let _ ← rewriteByEq v true
            try
              evalTactic (← `(tactic| first
                | (bicategory; done)
                | (functor_coherence; done)
                | (interchange_transport; done)))
              pure (← getUnsolvedGoals).isEmpty
            catch _ => pure false) <|> pure false
        else pure false
      logInfo m!"  match={matched} closes={closes}"
      if matched && !closes then
        withoutModifyingState (do
          let _ ← rewriteByEq v true
          logInfo m!"  RESIDUE:\
            {indentExpr (← instantiateMVars (← (← getMainGoal).getType))}")

elab_rules : tactic
  | `(tactic| bicat_normalize using $h [$ls,*]) => do
      unless (← usingCore h (coeLemmas ls)).isSome do
        throwError "bicat_normalize using: no lifting of the hypothesis matched \
          a run of the goal, or the residue did not close. Run \
          `normalize_audit` on the goal, and check that the hypothesis is an \
          equation of 2-cells in a bicategory reachable from the goal by `map₂`."
  | `(tactic| bicat_normalize using $h) => do
      unless (← usingCore h #[]).isSome do
        throwError "bicat_normalize using: no lifting of the hypothesis matched \
          a run of the goal, or the residue did not close. Run \
          `normalize_audit` on the goal, and check that the hypothesis is an \
          equation of 2-cells in a bicategory reachable from the goal by `map₂`."
  | `(tactic| bicat_normalize_transport using $h [$ls,*]) => do
      unless (← usingCore h (coeLemmas ls) true true).isSome do
        throwError "bicat_normalize_transport using: no exact replay of the \
          transport-tolerant search closed the goal."
  | `(tactic| bicat_normalize_transport using $h) => do
      unless (← usingCore h #[] true true).isSome do
        throwError "bicat_normalize_transport using: no exact replay of the \
          transport-tolerant search closed the goal."
  | `(tactic| bicat_normalize? using $h [$ls,*]) => do
      match ← usingCore h (coeLemmas ls) true with
      | some r => logInfo m!"bicat_normalize? using closed the goal via: {r}"
      | none => throwError "bicat_normalize? using: nothing matched.\n\
          {← auditReport}"
  | `(tactic| bicat_normalize? using $h) => do
      match ← usingCore h #[] true with
      | some r => logInfo m!"bicat_normalize? using closed the goal via: {r}"
      | none => throwError "bicat_normalize? using: nothing matched.\n\
          {← auditReport}"
  | `(tactic| bicat_rewrite using $h [$ls,*]) => do
      unless (← usingCore h (coeLemmas ls) false false false).isSome do
        throwError
          "bicat_rewrite using: no lifting of the hypothesis matched a run of \
          the goal."
  | `(tactic| bicat_rewrite using $h) => do
      unless (← usingCore h #[] false false false).isSome do
        throwError
          "bicat_rewrite using: no lifting of the hypothesis matched a run of \
          the goal."
  | `(tactic| bicat_rewrite? using $h [$ls,*]) => do
      match ← usingCore h (coeLemmas ls) true false false with
      | some r => logInfo m!"bicat_rewrite? using rewrote the goal via: {r}"
      | none => throwError "bicat_rewrite? using: nothing matched."
  | `(tactic| bicat_rewrite? using $h) => do
      match ← usingCore h #[] true false false with
      | some r => logInfo m!"bicat_rewrite? using rewrote the goal via: {r}"
      | none => throwError "bicat_rewrite? using: nothing matched."
  | `(tactic| bicat_rewrite using $h normalizing [$ls,*]) => do
      unless (← usingCore h ls.getElems false false false).isSome do
        throwError
          "bicat_rewrite using: no endpoint-normalized lifting matched the goal."
  | `(tactic| bicat_rewrite? using $h normalizing [$ls,*]) => do
      match ← usingCore h ls.getElems true false false with
      | some r => logInfo m!"bicat_rewrite? using rewrote the goal via: {r}"
      | none => throwError
          "bicat_rewrite? using: no endpoint-normalized lifting matched the goal."
  | `(tactic| bicat_rewrite_exact using $h normalizing [$ls,*]) =>
      withRelaxedTransparency <| withMainContext do
      let pf ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      -- Normalize endpoint aliases before collecting generators or constructing
      -- replay slot. Doing this only inside final coherence bridge is too late:
      -- `slotStep` has already synthesized the `⊗≫` fillers against old
      -- endpoints by then.
      let goal ← getMainGoal
      let goal₁ ← goal.assert `hUsing (← inferType pf) (← instantiateMVars pf)
      let (_, goal₂) ← goal₁.intro1P
      replaceMainGoal [goal₂]
      -- `simp only` may report "made no progress" when caller has already put
      -- both sides in requested alphabet. That is successful precondition, not
      -- tactic failure.
      try
        evalTactic (← `(tactic| simp only [$ls,*] at $(mkIdent `hUsing):ident ⊢))
      catch _ => pure ()
      if (← getUnsolvedGoals).isEmpty then return
      let normalizedPf ← withMainContext do
        let some d := (← getLCtx).findFromUserName? `hUsing
          | throwError
              "bicat_rewrite_exact using: lost the normalized equation"
        pure (mkFVar d.fvarId)
      let notes ← IO.mkRef (#[] : Array MessageData)
      unless ← rewriteByEq normalizedPf false (some notes) do
        for note in ← notes.get do logInfo note
        throwError
          "bicat_rewrite_exact using: the prepared equation did not match a \
          generator run."

end CategoryTheory.Normalize

end
