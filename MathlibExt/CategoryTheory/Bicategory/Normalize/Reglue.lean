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

public import MathlibExt.CategoryTheory.Bicategory.Normalize.Blocks

public meta section


/-!
# Normalize.Reglue — canonical ⊗≫ re-gluing, retained-index rewrite, and audit

Canonical re-gluing reconstructs a 2-cell goal from its layer word, exposing
a single `⊗≫` slot per strand interval for local editing.

Public API:

* `reglue`, `reglue_lhs`, `reglue_rhs` — basic re-gluing
* `reglue_merge`, `reglue_merge_lhs`, `reglue_merge_rhs` — merged-block form
  composing consecutive layers on the same strand interval
* `reglue_rewrite_lhs using`, `reglue_rewrite_rhs using` — retained-index
  rewrite finding a unique contiguous occurrence and lifting with `congrArg`
* `reglue_rewrite_*_as` — hypothesis-retaining variants
* `reglue_audit` — layer census diagnostic via `logInfo`

Trace class `CategoryTheory.Normalize.reglue` gates marker output;
`reglue_audit` emits unconditionally. Soundness via `bicategory` equality
at each stage with type-checked final proof.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

/-- Opt-in trace for Reglue marker diagnostics. Enable with
`set_option trace.CategoryTheory.Normalize.reglue true`. -/
initialize Lean.registerTraceClass `CategoryTheory.Normalize.reglue

/-- Which side to re-glue. -/
inductive Side where
  | lhs | rhs | both
  deriving BEq, Inhabited

/-- Merge consecutive layers that act on the *same strand interval* into one
generator, so the whole block lands in a single `⊗≫` slot. Two layers merge
only when their positions agree, the first's target width is the second's
source width, and the first's target 1-cell is defeq to the second's source
1-cell — otherwise the composite would not typecheck and the pair is left
alone. -/
def mergeItems (items : Array Interchange.Item) :
    MetaM (Array Interchange.Item) := do
  let mut out : Array Interchange.Item := #[]
  for it in items do
    if out.size > 0 then
      let prev := out[out.size - 1]!
      if prev.pos == it.pos && prev.tgtW == it.srcW then
        let some pty ← Interchange.homApp prev.gen |
          out := out.push it; continue
        let some ity ← Interchange.homApp it.gen |
          out := out.push it; continue
        if ← withNewMCtxDepth (isDefEq (pty.getArg! 3) (ity.getArg! 2)) then
          if let some g ←
              observing? (mkAppM ``CategoryStruct.comp #[prev.gen, it.gen]) then
            out := out.set! (out.size - 1)
              { prev with gen := g, tgtAtoms := it.tgtAtoms }
            continue
      out := out.push it
    else
      out := out.push it
  return out

/-- The canonical `⊗≫` chain of one side, together with `bicategory`'s proof
that the side equals it. `merge` composes consecutive same-interval layers into
one slot. -/
def canonicalChain (side : Expr) (merge : Bool) :
    TacticM (Expr × Expr × Nat) := do
  let some hty ← Interchange.homApp side
    | throwError "reglue: not a 2-cell:{indentExpr side}"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  let items ← Interchange.collect side #[] #[]
  let items ← if merge then mergeItems items else pure items
  let (words, _) ← Interchange.simulate C.w0 items
  let mut blks := #[]
  for i in [0:items.size] do
    blks := blks.push (← Interchange.blockOf words[i]! C.a0 items[i]!)
  let ch ← Interchange.chain C.wStart blks C.wStop
  let pf ←
    try Interchange.byBicategory (← mkEq side ch)
    catch ex =>
      throwError "reglue: the coherence bridge failed — the side is not a \
coherent re-gluing of its own layer word. The usual cause is that a \
cancellation loop has already rewritten the goal into `≪≫` / `◁ᵢ` iso form; \
re-glue BEFORE cancelling. Run `reglue_audit` to see the layer word that was \
extracted.\n{ex.toMessageData}"
  return (ch, pf, items.size)

/-- Re-glue the requested side(s) of the goal. -/
def reglueCore (side : Side) (merge : Bool) : TacticM (Nat × Nat) :=
    withRelaxedTransparency <| withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "reglue: goal is not an equation of 2-cells"
  let mut lhs' := lhs
  let mut rhs' := rhs
  let mut lpf? : Option Expr := none
  let mut rpf? : Option Expr := none
  let mut ln := 0
  let mut rn := 0
  if side == .lhs || side == .both then
    let (c, p, n) ← canonicalChain lhs merge
    lhs' := c; lpf? := some p; ln := n
  if side == .rhs || side == .both then
    let (c, p, n) ← canonicalChain rhs merge
    rhs' := c; rpf? := some p; rn := n
  let newTy ← mkEq lhs' rhs'
  let nmv ← mkFreshExprSyntheticOpaqueMVar newTy
  let lpf ← match lpf? with | some p => pure p | none => mkEqRefl lhs
  let rpf ← match rpf? with | some p => pure p | none => mkEqRefl rhs
  let final ←
    mkAppM ``Eq.trans #[lpf, ← mkAppM ``Eq.trans #[nmv, ← mkAppM ``Eq.symm #[rpf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError "reglue: internal error, constructed proof has the wrong type"
  goal.assign final
  replaceMainGoal [nmv.mvarId!]
  return (ln, rn)

/-- Right-associated vertical composite of a nonempty factor array. -/
partial def composeFactors (xs : Array Expr) : MetaM Expr := do
  if xs.isEmpty then
    throwError "reglue_rewrite: internal error, empty factor chain"
  if xs.size == 1 then return xs[0]!
  mkAppM ``CategoryStruct.comp #[xs[0]!, ← composeFactors (xs.extract 1 xs.size)]

/-- Lift an equality through an expression-valued context. -/
private def congrUnderEq (pf : Expr) (f : Expr → MetaM Expr) : MetaM Expr := do
  let some (_, a, _) := (← whnfR (← inferType pf)).eq?
    | throwError "reglue_rewrite: internal error, expected an equality proof"
  let aty ← inferType a
  let ctx ← withLocalDeclD `x aty fun x => do
    mkLambdaFVars #[x] (← f x)
  mkCongrArg ctx pf

/-- Reassociate `(left ≫ right)` to a right-associated composite, assuming
`left` is already right-associated. The certificate is linear in the number of
factors and uses only `Category.assoc` and `congrArg`. -/
private partial def appendRightAssociated (left right : Expr) :
    MetaM (Expr × Expr) := do
  if left.isAppOfArity ``CategoryStruct.comp 7 then
    let a := left.getArg! 5
    let b := left.getArg! 6
    let (tail, tailPf) ← appendRightAssociated b right
    let assocPf ← mkAppM ``Category.assoc #[a, b, right]
    let lifted ← congrUnderEq tailPf fun x => mkAppM ``CategoryStruct.comp #[a, x]
    let out ← mkAppM ``CategoryStruct.comp #[a, tail]
    return (out, ← mkAppM ``Eq.trans #[assocPf, lifted])
  else
    let out ← mkAppM ``CategoryStruct.comp #[left, right]
    return (out, ← mkEqRefl out)

/-- Normalize a vertical-composition tree to the right and return a proof of
the normalization. Unlike `simp only [Category.assoc]`, this does not search or
inspect the ambient tricategorical goal, so it remains cheap even when the
generator contains large dependent terms. -/
private partial def rightAssociate (e : Expr) : MetaM (Expr × Expr) := do
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    let a := e.getArg! 5
    let b := e.getArg! 6
    let (a', aPf) ← rightAssociate a
    let (b', bPf) ← rightAssociate b
    let leftPf ← congrUnderEq aPf fun x => mkAppM ``CategoryStruct.comp #[x, b]
    let rightPf ← congrUnderEq bPf fun x => mkAppM ``CategoryStruct.comp #[a', x]
    let (out, assocPf) ← appendRightAssociated a' b'
    return (out, ← mkAppM ``Eq.trans
      #[leftPf, ← mkAppM ``Eq.trans #[rightPf, assocPf]])
  else
    return (e, ← mkEqRefl e)

/-- Find a unique occurrence of the left side of `pf` as a contiguous vertical
subchain of one merged generator. Return that generator's index and a proof
replacing the subchain. -/
def mergedGeneratorRewrite (items : Array Interchange.Item) (pf : Expr) :
    TacticM (Nat × Expr) := do
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK matcher-start"
  let some (_, a, _b) := (← whnfR (← instantiateMVars (← inferType pf))).eq?
    | throwError "reglue_rewrite: the supplied proof is not an equation"
  let needle := flattenComp a
  let mut hits : Array (Nat × Expr) := #[]
  for i in [0:items.size] do
    let factors := flattenComp items[i]!.gen
    if needle.size ≤ factors.size then
      for start in [0:factors.size - needle.size + 1] do
        let mut ok := true
        for j in [0:needle.size] do
          unless ← withNewMCtxDepth (isDefEq factors[start + j]! needle[j]!) do
            ok := false
        if ok then
          trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK factor-hit"
          let pre := factors.extract 0 start
          let post := factors.extract (start + needle.size) factors.size
          let aTy ← inferType a
          let ctx ← withLocalDeclD `segment aTy fun segment => do
            let body ←
              if pre.isEmpty && post.isEmpty then pure segment
              else if pre.isEmpty then
                mkAppM ``CategoryStruct.comp #[segment, ← composeFactors post]
              else if post.isEmpty then
                mkAppM ``CategoryStruct.comp #[← composeFactors pre, segment]
              else
                mkAppM ``CategoryStruct.comp
                  #[← composeFactors pre,
                    ← mkAppM ``CategoryStruct.comp
                      #[segment, ← composeFactors post]]
            mkLambdaFVars #[segment] body
          let before := ctx.beta #[a]
          let reassocTy ← mkEq items[i]!.gen before
          let (genNorm, genAssoc) ← rightAssociate items[i]!.gen
          trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK gen-normalized"
          let (beforeNorm, beforeAssoc) ← rightAssociate before
          trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK before-normalized"
          unless ← withNewMCtxDepth (isDefEq genNorm beforeNorm) do
            throwError "reglue_rewrite: matched factors did not have \
definitionally equal right-associated normal forms.\ngoal:\n{reassocTy}"
          let reassoc ← mkAppM ``Eq.trans
            #[genAssoc, ← mkAppM ``Eq.symm #[beforeAssoc]]
          trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK reassoc-built"
          let localPf ← mkCongrArg ctx pf
          hits := hits.push (i, ← mkAppM ``Eq.trans #[reassoc, localPf])
  match hits.size with
  | 0 =>
    throwError
      "reglue_rewrite: no merged generator contains the equation's left-hand side"
  | 1 => return hits[0]!
  | n =>
    throwError "reglue_rewrite: the equation has {n} merged-generator \
occurrences; the occurrence is ambiguous"

/-- Re-glue one 2-cell, rewrite its unique matching merged generator, and return
the rewritten cell together with a proof from the original. This
target-independent core can also transform a side of a local equality
hypothesis without asking `rw ... at h` to traverse the whole term. -/
def reglueRewriteSide (target pf : Expr) : TacticM (Expr × Expr) := do
  let some hty ← Interchange.homApp target
    | throwError "reglue_rewrite: selected side is not a 2-cell"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  let items ← mergeItems (← Interchange.collect target #[] #[])
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK items-merged"
  let (words, _) ← Interchange.simulate C.w0 items
  let mut blks := #[]
  for i in [0:items.size] do
    blks := blks.push (← Interchange.blockOf words[i]! C.a0 items[i]!)
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK blocks-built"
  let ch ← Interchange.chain C.wStart blks C.wStop
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK chain-built"
  let bridge ← if ← withNewMCtxDepth (isDefEq target ch) then
    trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK bridge-defeq"
    mkEqRefl target
  else
    try Interchange.byBicategory (← mkEq target ch)
    catch ex =>
      throwError "reglue_rewrite: the coherence bridge failed.\n{ex.toMessageData}"
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK bridge-built"
  let (idx, genPf) ← mergedGeneratorRewrite items pf
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK generator-rewritten"
  let it := items[idx]!
  let genTy ← inferType it.gen
  let blockPf ← withLocalDeclD `generator genTy fun generator => do
    let body ←
      Interchange.blockOf words[idx]! C.a0 { it with gen := generator }
    let ctx ← mkLambdaFVars #[generator] body
    mkCongrArg ctx genPf
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK block-proof-built"
  let some (_, _, newBlock) := (← whnfR (← inferType blockPf)).eq?
    | throwError
        "reglue_rewrite: internal error, lifted block proof is not an equation"
  let oldBlock := blks[idx]!
  let blockTy ← inferType oldBlock
  let chainPf ← withLocalDeclD `block blockTy fun block => do
    let body ← Interchange.chain C.wStart (blks.set! idx block) C.wStop
    let ctx ← mkLambdaFVars #[block] body
    mkCongrArg ctx blockPf
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK chain-proof-built"
  let ch' ← Interchange.chain C.wStart (blks.set! idx newBlock) C.wStop
  let targetPf ← mkAppM ``Eq.trans #[bridge, chainPf]
  trace[CategoryTheory.Normalize.reglue] "REGLUE_MARK target-proof-built"
  return (ch', targetPf)

/-- Re-glue one side after merging consecutive same-interval layers, then
rewrite the unique merged generator matching the left-hand side of `pf`. The
matched block index is retained while the chain is built, so the rewrite is
lifted with two `congrArg`s instead of asking `rw` to search an enormous
dependent tricategorical goal. -/
def reglueRewriteCore (side : Side) (pf : Expr) : TacticM Unit :=
    withRelaxedTransparency <| withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "reglue_rewrite: goal is not an equation of 2-cells"
  let target := if side == .lhs then lhs else rhs
  let (target', targetPf) ← reglueRewriteSide target pf
  let (lhs', rhs') := if side == .lhs then (target', rhs) else (lhs, target')
  let nmv ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' rhs')
  let lpf ← if side == .lhs then pure targetPf else mkEqRefl lhs
  let rpf ← if side == .lhs then mkEqRefl rhs else pure targetPf
  let final ←
    mkAppM ``Eq.trans #[lpf, ← mkAppM ``Eq.trans #[nmv, ← mkAppM ``Eq.symm #[rpf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError
      "reglue_rewrite: internal error, constructed proof has the wrong type"
  goal.assign final
  replaceMainGoal [nmv.mvarId!]

/-- **Put both sides of the goal into canonical `⊗≫` form**:
`𝟙 start ⊗≫ layer₁ ⊗≫ … ⊗≫ 𝟙 stop`, with the layers in the order they occur
and exactly one coherence filler between consecutive layers. Replaces the
hand-written `refine (show _ = 𝟙 X ⊗≫ … ⊗≫ 𝟙 Y from by bicategory).trans ?_`,
with the atom list computed rather than transcribed from a `pp.deepTerms` dump. -/
elab "reglue" : tactic => do let _ ← reglueCore .both false

/-- `reglue`, on the left-hand side only. -/
elab "reglue_lhs" : tactic => do let _ ← reglueCore .lhs false

/-- `reglue`, on the right-hand side only. -/
elab "reglue_rhs" : tactic => do let _ ← reglueCore .rhs false

/-- `reglue`, additionally composing consecutive layers on the same strand
interval into a single `⊗≫` slot — so that a whole block acting on one strand
becomes one 2-cell and a single `whisker_exchange` moves it. -/
elab "reglue_merge" : tactic => do let _ ← reglueCore .both true

/-- `reglue_merge`, on the left-hand side only. -/
elab "reglue_merge_lhs" : tactic => do let _ ← reglueCore .lhs true

/-- `reglue_merge`, on the right-hand side only. -/
elab "reglue_merge_rhs" : tactic => do let _ ← reglueCore .rhs true

/-- Merge the left side into canonical blocks and rewrite one uniquely matched
merged generator without a global rewrite traversal. -/
syntax "reglue_rewrite_lhs" " using " term : tactic

/-- Right-side form of `reglue_rewrite_lhs`. -/
syntax "reglue_rewrite_rhs" " using " term : tactic

elab_rules : tactic
  | `(tactic| reglue_rewrite_lhs using $h) => withMainContext do
      let pf ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      reglueRewriteCore .lhs (← instantiateMVars pf)
  | `(tactic| reglue_rewrite_rhs using $h) => withMainContext do
      let pf ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      reglueRewriteCore .rhs (← instantiateMVars pf)

/-- Build a named local equality by applying the retained-index left-side
rewrite to another equality hypothesis. The original hypothesis is retained. -/
syntax "reglue_rewrite_lhs_as " ident " using " term " at " ident : tactic
/-- Like `reglue_rewrite_lhs_as` but on the right side of the target
equality hypothesis. Builds a new local equality retaining the original. -/
syntax "reglue_rewrite_rhs_as " ident " using " term " at " ident : tactic

elab_rules : tactic
  | `(tactic| reglue_rewrite_lhs_as $newH using $h at $oldH) =>
      withRelaxedTransparency <| withMainContext do
      let pf ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      let oldId ← getFVarId oldH
      let oldPf := mkFVar oldId
      let oldTy ← instantiateMVars (← inferType oldPf)
      let some (_, lhs, rhs) := (← whnfR oldTy).eq?
        | throwError "reglue_rewrite_lhs_as: hypothesis is not an equation"
      let (lhs', lhsPf) ← reglueRewriteSide lhs (← instantiateMVars pf)
      let newTy ← mkEq lhs' rhs
      let newPf ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[lhsPf], oldPf]
      unless ← isDefEq (← inferType newPf) newTy do
        throwError "reglue_rewrite_lhs_as: constructed proof has the wrong type"
      let goal ← getMainGoal
      let goal₁ ← goal.assert newH.getId newTy newPf
      let (_, goal₂) ← goal₁.intro1P
      replaceMainGoal [goal₂]
  | `(tactic| reglue_rewrite_rhs_as $newH using $h at $oldH) =>
      withRelaxedTransparency <| withMainContext do
      let pf ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      let oldId ← getFVarId oldH
      let oldPf := mkFVar oldId
      let oldTy ← instantiateMVars (← inferType oldPf)
      let some (_, lhs, rhs) := (← whnfR oldTy).eq?
        | throwError "reglue_rewrite_rhs_as: hypothesis is not an equation"
      let (rhs', rhsPf) ← reglueRewriteSide rhs (← instantiateMVars pf)
      let newTy ← mkEq lhs rhs'
      let newPf ← mkAppM ``Eq.trans #[oldPf, rhsPf]
      unless ← isDefEq (← inferType newPf) newTy do
        throwError "reglue_rewrite_rhs_as: constructed proof has the wrong type"
      let goal ← getMainGoal
      let goal₁ ← goal.assert newH.getId newTy newPf
      let (_, goal₂) ← goal₁.intro1P
      replaceMainGoal [goal₂]

/-- Diagnostic: the layer word `reglue` extracts from each side, with each
layer's strand interval, and whether the coherence bridge succeeds. Emits no
proof.

Read it when `reglue` fails: a side whose layer count is far larger than you
expect has usually been rewritten into `≪≫` / `◁ᵢ` iso form by a cancellation
loop (re-glue BEFORE cancelling), and a side with an unexpected layer is
usually an opaque structural cell that `collect` has classified as a
generator. -/
elab "reglue_audit" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "reglue_audit: goal is not an equation of 2-cells"
  for (nm, side) in [("LHS", lhs), ("RHS", rhs)] do
    let items ← Interchange.collect side #[] #[]
    let merged ← mergeItems items
    let mut msg := m!"{nm}: {items.size} layer(s), {merged.size} after merging"
    logInfo msg
    for it in items do
      logInfo m!"  @{it.pos} width {it.srcW}→{it.tgtW}: {it.gen}"
    let ok ←
      try
        let _ ← canonicalChain side false
        pure true
      catch _ => pure false
    logInfo m!"  coherence bridge: {ok}"

end CategoryTheory.Normalize

end
