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
public import MathlibExt.CategoryTheory.Bicategory.Normalize.Reglue
public import Lean.Util.NumObjs

public meta section


/-!
# Normalize.InterchangeProfile — profiling for interchange normalizer

Bounded non-invasive profiling: all tactics leave goal untouched, only `logInfo`.

* `interchange_profile` — stage: word width, raw/reduced counts, search outcome,
  bridge-count estimate. No `replay`, no `bicategory`.
* `interchange_replay_trace n` — per-bridge time and `numObjs` over `n` steps.
* `spine`, `spineFull`, `H1Grade`, `interchange_h1_trace n` — grades `h1`
  distance on ladder `syntactic / defeq / assoc-only / coherence`.
* `interchange_h1_probe k`, `tryDischarge`, `walkSteps n` — fast-forward to
  step `k`, reconstruct `h1 : cur = Pre ≫ mid ≫ Post`, report alignment.
* `unfoldBicat`, `compSpine`, `foldComp` — unfold `⊗≫` to `≫` and re-fold.
* `interchange_window_probe k`, `windowOf`, `interchange_window_sample` — isolate
  differing window `cw↔tw` within `cs↔ts`, compare full vs window cost.
* `interchange_lift_probe k`, `reglue_cost` — lift and cost probes.

Timing via `IO.monoMsNow` is nondeterministic; tests must not pin ms.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

/-- Wall-clock a `TacticM` action, returning the result and elapsed milliseconds. -/
def timed {α} (act : TacticM α) : TacticM (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a ← act
  let t1 ← IO.monoMsNow
  return (a, t1 - t0)

/-- Extract the current goal's equation of 2-cells and the `Ctx` built from its left side. -/
def goalCtx : TacticM (Interchange.Ctx × Expr × Expr) := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange_profile: goal is not an equation of 2-cells"
  let some hty ← Interchange.homApp lhs
    | throwError "interchange_profile: goal is not an equation of 2-cells"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  return (C, lhs, rhs)

/-- Extract goal ctx with `interchange_window_probe` label. -/
def goalCtxWindowProbe : TacticM (Interchange.Ctx × Expr × Expr) := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange_window_probe: goal is not an equation of 2-cells"
  let some hty ← Interchange.homApp lhs
    | throwError "interchange_window_probe: goal is not an equation of 2-cells"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  return (C, lhs, rhs)

/-- Extract goal ctx with `reglue_cost` label. -/
def goalCtxReglue : TacticM (Interchange.Ctx × Expr × Expr) := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "reglue_cost: goal is not an equation of 2-cells"
  let some hty ← Interchange.homApp lhs
    | throwError "reglue_cost: goal is not an equation of 2-cells"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  return (C, lhs, rhs)

/-- Extract goal ctx with `interchange_window_sample` label. -/
def goalCtxWindowSample : TacticM (Interchange.Ctx × Expr × Expr) := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange_window_sample: goal is not an equation of 2-cells"
  let some hty ← Interchange.homApp lhs
    | throwError "interchange_window_sample: goal is not an equation of 2-cells"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  return (C, lhs, rhs)

/-- Extract goal ctx with `interchange_lift_probe` label. -/
def goalCtxLiftProbe : TacticM (Interchange.Ctx × Expr × Expr) := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange_lift_probe: goal is not an equation of 2-cells"
  let some hty ← Interchange.homApp lhs
    | throwError "interchange_lift_probe: goal is not an equation of 2-cells"
  let C : Interchange.Ctx :=
    { w0 := Interchange.flatten1 (hty.getArg! 2)
      a0 := (← Interchange.homObjs (hty.getArg! 2)).1
      wStart := hty.getArg! 2
      wStop := hty.getArg! 3 }
  return (C, lhs, rhs)

/--
Stage analysis for the interchange normalizer.

Reports word width, raw layer counts on each side, `numObjs` sizes, reduced word
sizes and step counts, whether the bounded recognized-reduction outputs agree
in length, the strict search result, the number of slot obligations, and a
conditional upper estimate for bridge calls. Same-position runs indicate
possible grouping; they do not establish a lower bound on coherence calls.
This tactic is cheap: no `replay`, no `byBicategory`. Goal left untouched.
-/
elab "interchange_profile" : tactic => withMainContext do
  let ((C, lhs, rhs), tCtx) ← timed goalCtx
  let ((la, ra), tCollect) ← timed do
    pure (← Interchange.collect lhs #[] #[], ← Interchange.collect rhs #[] #[])
  logInfo m!"word width {C.w0.size}; raw layers L={la.size} R={ra.size}  \
[collect {tCollect} ms, ctx {tCtx} ms]"
  logInfo m!"  LHS numObjs {← Expr.numObjs lhs}, RHS numObjs {← Expr.numObjs rhs}"
  let ((la', stepsL), tRedL) ← timed (Interchange.reduceWord la #[] la.size)
  let ((ra', stepsR), tRedR) ← timed (Interchange.reduceWord ra #[] ra.size)
  logInfo m!"reduceWord: L {la.size}→{la'.size} in {stepsL.size} step(s) [{tRedL} ms], \
R {ra.size}→{ra'.size} in {stepsR.size} step(s) [{tRedR} ms]"
  if la'.size != ra'.size then
    logInfo m!"  BOUNDED REDUCTION OUTPUTS DIFFER IN LENGTH ({la'.size} vs {ra'.size}) — \
`interchange` would refuse these recognizer outputs; no minimality is certified"
    return
  let (strict?, tStrict) ← timed (Interchange.search ra' true 4000 la' 0 #[])
  match strict? with
  | some tr =>
      logInfo m!"search strict: {tr.size} transposition(s) [{tStrict} ms]"
      let total := stepsL.size + tr.size + stepsR.size
      logInfo m!"SLOT OBLIGATIONS: {total} \
(L {stepsL.size} + swap {tr.size} + R {stepsR.size}). Each may use definitional \
reflexivity or request a coherence bridge. Upper estimate: {total} slot bridge \
requests plus 1 final driver bridge; actual branch counts require instrumentation."
      for (nm, sts) in [("LHS", stepsL ++ tr), ("RHS", stepsR)] do
        if sts.isEmpty then continue
        let posOf : Interchange.Step → Nat
          | .swap i => i
          | .cancel i _ => i
        let ps := sts.map posOf
        let mut runs := 1
        let mut distinct : Array Nat := #[ps[0]!]
        for i in [1:ps.size] do
          if ps[i]! != ps[i-1]! then runs := runs + 1
          unless distinct.contains ps[i]! do distinct := distinct.push ps[i]!
        logInfo m!"  {nm} step positions: {ps}"
        logInfo m!"  {nm}: {ps.size} step(s) at {distinct.size} distinct position(s), \
{runs} maximal same-position run(s). These are grouping opportunities, not a \
lower bound on coherence calls; definitional branches may need no bridge."
  | none =>
      logInfo m!"search strict: FAILED [{tStrict} ms] — \
`interchange'` would then try non-strict search"

/--
Replay trace: per-step marginal cost in one forward pass.

`replay` is compositional with state `(cur, pf, items)`, so replaying `k+1` steps
is replaying `k` and feeding the state back. Driving it one step at a time costs
the same replay API as a truncated run of length `n`, yielding `n` marginal
slot measurements rather than a count of required coherence calls.
`n` caps the number of steps; `n = 0` reports only totals and extrapolated estimates.

Diagnostics are accumulated into an array and emitted after the loop so they are
not lost by `SavedState.restore` rollbacks.
-/
elab "interchange_replay_trace" nStx:num : tactic => withMainContext do
  let (C, lhs, rhs) ← goalCtx
  let la ← Interchange.collect lhs #[] #[]
  let ra ← Interchange.collect rhs #[] #[]
  let (la', stepsL) ← Interchange.reduceWord la #[] la.size
  let (ra', stepsR) ← Interchange.reduceWord ra #[] ra.size
  let tr ← match ← Interchange.search ra' true 4000 la' 0 #[] with
    | some tr => pure tr
    | none => throwError "interchange_replay_trace: the strict search failed; nothing to replay"
  let (side, start, items₀, steps) :=
    if (stepsL ++ tr).size ≥ stepsR.size then ("LHS", lhs, la, stepsL ++ tr)
    else ("RHS", rhs, ra, stepsR)
  let n := min nStx.getNat steps.size
  let mut out : Array MessageData :=
    #[m!"replaying the {side} move list, {n} of {steps.size} step(s) \
(LHS {(stepsL ++ tr).size}, RHS {stepsR.size})"]
  let mut cur := start
  let mut items := items₀
  let mut total := 0
  let mut totalObjs := 0
  for k in [0:n] do
    let ((cur', pf', items'), t) ← timed (Interchange.replay C cur items (steps.extract k (k+1)))
    let objs ← Expr.numObjs pf'
    let curObjs ← Expr.numObjs cur'
    total := total + t
    totalObjs := totalObjs + objs
    out := out.push m!"  step {k}: {t} ms, this step's certificate numObjs {objs}, \
cur numObjs {curObjs}, cumulative {total} ms / {totalObjs} certificate objs"
    cur := cur'; items := items'
  out := out.push m!"TOTAL over {n} step(s): {total} ms, {totalObjs} certificate objs; \
mean {total / (max n 1)} ms and {totalObjs / (max n 1)} objs per replayed slot; \
extrapolated to all {steps.size}: {total * steps.size / (max n 1)} ms, \
{totalObjs * steps.size / (max n 1)} objs"
  for m in out do logInfo m

/-! ### Spine analysis and H1 grading -/

/--
The `≫` / `⊗≫` spine of a 2-cell, including structural cells but not the
coherence filler that `⊗≫` inserts. Used to distinguish associativity differences
from generator presence.
-/
partial def spine (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    spine e.appFn!.appArg! ++ spine e.appArg!
  else if e.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
    spine (e.getArg! 9) ++ spine (e.getArg! 10)
  else
    #[e]

/--
`spine`, keeping the coherence filler that `⊗≫` inserts
(`bicategoricalComp`'s `BicategoricalCoherence` instance argument, index 8).

A `spine` that drops the filler is blind to differences arising from split-point
moves, because the filler is exactly where a change of split lands. This variant
retains it as an explicit factor so width comparisons remain faithful.
-/
partial def spineFull (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    spineFull e.appFn!.appArg! ++ spineFull e.appArg!
  else if e.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
    spineFull (e.getArg! 9) ++ #[e.getArg! 8] ++ spineFull (e.getArg! 10)
  else
    #[e]

/-- Grading of distance between `cur` and the `Pre ≫ mid ≫ Post` target that `h1` must bridge. -/
inductive H1Grade where
  /-- Syntactically equal: `h1` would be `Eq.refl`. -/
  | syntactic
  /-- Definitionally equal at the named transparency: `Eq.refl` still typechecks. -/
  | defeqAt (t : String)
  /-- An actual `simp only [Category.assoc]` synthetic discharge succeeded. -/
  | assocOnly
  /-- The association-only check did not close; block-spine lengths and
  visible generator agreement describe the gap without certifying a cure. -/
  | coherence (nCur nTgt : Nat) (gensAgree : Bool)

/-- Grade an actual `h1` pair. Equal filler-dropping spines are only a
candidate for the association-only check; a real synthetic proof must close
before `assocOnly` is reported. Other cases remain unresolved by this check. -/
def gradeH1 (cur target : Expr) : TacticM H1Grade := do
  if cur == target then return .syntactic
  if ← withNewMCtxDepth (withReducible (isDefEq cur target)) then
    return .defeqAt "reducible"
  if ← withNewMCtxDepth (withTransparency .instances (isDefEq cur target)) then
    return .defeqAt "instances"
  if ← withNewMCtxDepth (isDefEq cur target) then return .defeqAt "default"
  let sc := spine cur
  let st := spine target
  if sc == st then
    let proof ← byTactic (← `(tactic| simp only [Category.assoc])) (← mkEq cur target)
    if proof.isSome then return .assocOnly
  let gens := fun (a : Array Expr) =>
    a.filter (fun e => !Interchange.isStructuralHead e)
  return .coherence sc.size st.size (gens sc == gens st)

/--
Gating diagnosis: grades `h1` by syntactic/definitional checks and, for a
matching visible spine, an actual association-only synthetic discharge.

Replays the move list maintaining `cur` and `items` exactly as `replay` does but
without building coherence proofs — the slot state's `Pre ≫ mid' ≫ Post` is computed
directly — and grades, at every step, how far `cur` is from the `Pre ≫ mid ≫ Post`
that `h1` would have to bridge.

This distinguishes syntactic/definitional equality and a proved association-only
case. Remaining grades describe an unresolved gap, not a coherence certificate.
`n` caps the number of steps graded. Association-only labels require a
successful synthetic proof using only `Category.assoc`; full coherence is
not inferred from a spine that erases fillers.
-/
elab "interchange_h1_trace" nStx:num : tactic => withMainContext do
  let (C, lhs, rhs) ← goalCtx
  let la ← Interchange.collect lhs #[] #[]
  let ra ← Interchange.collect rhs #[] #[]
  let (la', stepsL) ← Interchange.reduceWord la #[] la.size
  let (ra', stepsR) ← Interchange.reduceWord ra #[] ra.size
  let tr ← match ← Interchange.search ra' true 4000 la' 0 #[] with
    | some t => pure t
    | none => throwError "interchange_h1_trace: the strict search failed"
  let (side, start, items₀, steps) :=
    if (stepsL ++ tr).size ≥ stepsR.size then ("LHS", lhs, la, stepsL ++ tr)
    else ("RHS", rhs, ra, stepsR)
  let n := min nStx.getNat steps.size
  let mut out : Array MessageData := #[m!"{side}: grading {n} of {steps.size} `h1` obligation(s)"]
  let mut cur := start
  let mut items := items₀
  let mut tally : Array (String × Nat) :=
    #[("syntactic", 0), ("defeq", 0), ("assoc-only", 0), ("coherence", 0)]
  let bump := fun (t : Array (String × Nat)) (k : Nat) =>
    t.set! k (t[k]!.1, t[k]!.2 + 1)
  for k in [0:n] do
    let st : Interchange.Step := steps[k]?.getD (.swap 0)
    let p := match st with
      | .swap i => i
      | .cancel i _ => i
    let x := items[p]!
    let (words, _) ← Interchange.simulate C.w0 items
    let word := words[p]!
    let objs ← Interchange.objsOf word C.a0
    let (rwPf, sufWord0, items') ← match st with
      | Interchange.Step.swap _ => do
          let y := items[p+1]!
          let some (fst, snd) := Interchange.swapAdj x y
            | throwError m!"interchange_h1_trace: overlapping transposition at {p}"
          let (lft, rgt, flipped) :=
            if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
          let iA := lft.pos
          let iM := lft.pos + lft.srcW
          let iR := rgt.pos
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let M ← Interchange.nest (word.extract iM iR) objs[iM]!
          let Z ← Interchange.nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
          let base ← mkAppM ``Interchange.swap_blocks #[A, lft.gen, M, rgt.gen, Z]
          let pf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
          let after := word.extract 0 iA ++ lft.tgtAtoms ++ word.extract iM iR ++
            rgt.tgtAtoms ++ word.extract (iR + rgt.srcW) word.size
          pure (pf, after, (items.set! p fst).set! (p+1) snd)
      | Interchange.Step.cancel _ wit => do
          let y := items[p+1]!
          let iA := x.pos
          let iZ := x.pos + x.srcW
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let Z ← Interchange.nest (word.extract iZ word.size) objs[iZ]!
          let pf ← mkAppM ``Interchange.cancel_block #[A, x.gen, y.gen, wit, Z]
          pure (pf, word, items.extract 0 p ++ items.extract (p+2) items.size)
    let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
      | throwError "interchange_h1_trace: slot lemma is not an equation"
    let some mhty ← Interchange.homApp mid
      | throwError "interchange_h1_trace: slot is not a 2-cell"
    let preItems := items.extract 0 p
    let sufItems := items.extract (p+2) items.size
    let (preWords, _) ← Interchange.simulate C.w0 preItems
    let mut preBlks := #[]
    for i in [0:preItems.size] do
      preBlks := preBlks.push (← Interchange.blockOf preWords[i]! C.a0 preItems[i]!)
    let (sufWords, _) ← Interchange.simulate sufWord0 sufItems
    let mut sufBlks := #[]
    for i in [0:sufItems.size] do
      sufBlks := sufBlks.push (← Interchange.blockOf sufWords[i]! C.a0 sufItems[i]!)
    let Pre ← Interchange.chain C.wStart preBlks (mhty.getArg! 2)
    let Post ← Interchange.chain (mhty.getArg! 3) sufBlks C.wStop
    let target ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid, Post]]
    let grade ← gradeH1 cur target
    match grade with
    | H1Grade.syntactic => tally := bump tally 0
    | H1Grade.defeqAt t =>
        tally := bump tally 1
        out := out.push m!"  step {k} (pos {p}): defeq at {t} — `Eq.refl` would typecheck"
    | H1Grade.assocOnly =>
        tally := bump tally 2
        out := out.push m!"  step {k} (pos {p}): ASSOC-ONLY — an actual synthetic \
`simp only [Category.assoc]` discharge succeeded"
    | H1Grade.coherence a b g =>
        tally := bump tally 3
        if k < 4 || k + 4 ≥ n then
          out := out.push m!"  step {k} (pos {p}): association-only check unresolved — \
visible spine {a} vs {b} factor(s), generator subsequences {if g then "AGREE" else "DIFFER"}; \
coherence or another proof may still be needed"
    cur ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid', Post]]
    items := items'
  out := out.push m!"TALLY over {n} step(s): {tally}"
  for m in out do logInfo m

/-! ### Splice probe and reusable walker -/

/-- Run `stx` on a synthesized goal `ty`, returning wall time and the proof's `numObjs`,
or `none` if it does not close the goal. Nothing is assigned to the real goal. -/
def tryDischarge (ty : Expr) (stx : TSyntax `tactic) : TacticM (Option (Nat × Nat)) := do
  let mv ← mkFreshExprSyntheticOpaqueMVar ty
  let t0 ← IO.monoMsNow
  let ok ←
    try
      let gs ← run mv.mvarId! (evalTactic stx)
      pure gs.isEmpty
    catch _ => pure false
  let t1 ← IO.monoMsNow
  unless ok do return none
  let pf ← instantiateMVars mv
  if pf.hasExprMVar then return none
  return some (t1 - t0, ← Expr.numObjs pf)

/--
Splice gate: real `h1` obligation, spine width alignment, and discharge ladder.

Fast-forwards the move list to step `k` without building proofs, reconstructing the
real `h1 : cur = Pre ≫ mid ≫ Post` that the slot would hand to `byBicategory`,
then logs its size, spine and spineFull alignments (common prefix, suffix, shared
factors), and tries a ladder of cheaper discharges, timing each and reporting
certificate size. Includes a same-run trivial `rfl` baseline.
-/
elab "interchange_h1_probe" kStx:num : tactic => withMainContext do
  let (C, lhs, rhs) ← goalCtx
  let la ← Interchange.collect lhs #[] #[]
  let ra ← Interchange.collect rhs #[] #[]
  let (la', stepsL) ← Interchange.reduceWord la #[] la.size
  let (ra', stepsR) ← Interchange.reduceWord ra #[] ra.size
  let tr ← match ← Interchange.search ra' true 4000 la' 0 #[] with
    | some t => pure t
    | none => throwError "interchange_h1_probe: the strict search failed"
  let (side, start, items₀, steps) :=
    if (stepsL ++ tr).size ≥ stepsR.size then ("LHS", lhs, la, stepsL ++ tr)
    else ("RHS", rhs, ra, stepsR)
  if steps.isEmpty then
    throwError "interchange_h1_probe: no steps to probe; goal is already normal"
  let target := min kStx.getNat (steps.size - 1)
  let mut out : Array MessageData := #[]
  let mut cur := start
  let mut items := items₀
  let mut h1Ty : Option Expr := none
  for k in [0:target + 1] do
    let st : Interchange.Step := steps[k]?.getD (.swap 0)
    let p := match st with
      | .swap i => i
      | .cancel i _ => i
    let x := items[p]!
    let (words, _) ← Interchange.simulate C.w0 items
    let word := words[p]!
    let objs ← Interchange.objsOf word C.a0
    let (rwPf, sufWord0, items') ← match st with
      | Interchange.Step.swap _ => do
          let y := items[p+1]!
          let some (fst, snd) := Interchange.swapAdj x y
            | throwError m!"interchange_h1_probe: overlapping transposition at {p}"
          let (lft, rgt, flipped) :=
            if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
          let iA := lft.pos
          let iM := lft.pos + lft.srcW
          let iR := rgt.pos
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let M ← Interchange.nest (word.extract iM iR) objs[iM]!
          let Z ← Interchange.nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
          let base ← mkAppM ``Interchange.swap_blocks #[A, lft.gen, M, rgt.gen, Z]
          let pf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
          let after := word.extract 0 iA ++ lft.tgtAtoms ++ word.extract iM iR ++
            rgt.tgtAtoms ++ word.extract (iR + rgt.srcW) word.size
          pure (pf, after, (items.set! p fst).set! (p+1) snd)
      | Interchange.Step.cancel _ wit => do
          let y := items[p+1]!
          let iA := x.pos
          let iZ := x.pos + x.srcW
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let Z ← Interchange.nest (word.extract iZ word.size) objs[iZ]!
          let pf ← mkAppM ``Interchange.cancel_block #[A, x.gen, y.gen, wit, Z]
          pure (pf, word, items.extract 0 p ++ items.extract (p+2) items.size)
    let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
      | throwError "interchange_h1_probe: slot lemma is not an equation"
    let some mhty ← Interchange.homApp mid
      | throwError "interchange_h1_probe: slot is not a 2-cell"
    let preItems := items.extract 0 p
    let sufItems := items.extract (p+2) items.size
    let (preWords, _) ← Interchange.simulate C.w0 preItems
    let mut preBlks := #[]
    for i in [0:preItems.size] do
      preBlks := preBlks.push (← Interchange.blockOf preWords[i]! C.a0 preItems[i]!)
    let (sufWords, _) ← Interchange.simulate sufWord0 sufItems
    let mut sufBlks := #[]
    for i in [0:sufItems.size] do
      sufBlks := sufBlks.push (← Interchange.blockOf sufWords[i]! C.a0 sufItems[i]!)
    let Pre ← Interchange.chain C.wStart preBlks (mhty.getArg! 2)
    let Post ← Interchange.chain (mhty.getArg! 3) sufBlks C.wStop
    let tgt ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid, Post]]
    if k == target then
      h1Ty := some (← mkEq cur tgt)
      out := out.push m!"{side} step {target} (pos {p}): the real `h1` obligation, \
lhs numObjs {← Expr.numObjs cur}, rhs numObjs {← Expr.numObjs tgt}"
      let sc := spine cur
      let stg := spine tgt
      let mut pre : Nat := 0
      while pre < sc.size && pre < stg.size && sc[pre]! == stg[pre]! do pre := pre + 1
      let mut suf : Nat := 0
      while suf < sc.size - pre && suf < stg.size - pre
          && sc[sc.size - 1 - suf]! == stg[stg.size - 1 - suf]! do suf := suf + 1
      let mut shared : Nat := 0
      for f in stg do if sc.contains f then shared := shared + 1
      out := out.push m!"  BLOCKS ONLY (fillers dropped): spine {sc.size} vs {stg.size}, \
common prefix {pre}, common suffix {suf}, {shared} of {stg.size} occur anywhere in `cur`"
      let fc := spineFull cur
      let ft := spineFull tgt
      let mut fpre : Nat := 0
      while fpre < fc.size && fpre < ft.size && fc[fpre]! == ft[fpre]! do fpre := fpre + 1
      let mut fsuf : Nat := 0
      while fsuf < fc.size - fpre && fsuf < ft.size - fpre
          && fc[fc.size - 1 - fsuf]! == ft[ft.size - 1 - fsuf]! do fsuf := fsuf + 1
      let mut fshared : Nat := 0
      for f in ft do if fc.contains f then fshared := fshared + 1
      out := out.push m!"  WITH FILLERS: spine {fc.size} vs {ft.size}, common prefix {fpre}, \
common suffix {fsuf}, {fshared} of {ft.size} occur anywhere in `cur`"
    cur ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid', Post]]
    items := items'
  let some ty := h1Ty | throwError "interchange_h1_probe: no obligation built"
  let ladder : Array (String × TSyntax `tactic) := #[
    ("rfl", ← `(tactic| rfl)),
    ("simp only [Category.assoc]", ← `(tactic| simp only [Category.assoc])),
    ("simp only [⊗≫ unfolded, refl homs, id_comp, assoc]",
      ← `(tactic| simp only [CategoryTheory.bicategoricalComp, Iso.refl_hom, Iso.trans_hom,
            Iso.symm_hom, Category.assoc, Category.id_comp, Category.comp_id])),
    ("bicategory", ← `(tactic| bicategory))]
  for (nm, stx) in ladder do
    match ← tryDischarge ty stx with
    | some (t, n) => out := out.push m!"  {nm}: CLOSED in {t} ms, certificate numObjs {n}"
    | none => out := out.push m!"  {nm}: did not close"
  let (_, tCtl) ← timed (tryDischarge (← mkEq (mkNatLit 1) (mkNatLit 1)) (← `(tactic| rfl)))
  out := out.push m!"  [control] trivial `rfl` in this same run: {tCtl} ms"
  for m in out do logInfo m

/-- Walk the move list without building any proof, returning for each step its
position, the `cur` the slot would be handed, and the `Pre ≫ mid ≫ Post` its `h1`
must reach. This is the reusable abstraction for later window diagnostics. -/
def walkSteps (n : Nat) : TacticM (Array (Nat × Expr × Expr)) := withMainContext do
  let (C, lhs, rhs) ← goalCtx
  let la ← Interchange.collect lhs #[] #[]
  let ra ← Interchange.collect rhs #[] #[]
  let (la', stepsL) ← Interchange.reduceWord la #[] la.size
  let (ra', stepsR) ← Interchange.reduceWord ra #[] ra.size
  let tr ← match ← Interchange.search ra' true 4000 la' 0 #[] with
    | some t => pure t
    | none => throwError "walkSteps: the strict search failed"
  let (start, items₀, steps) :=
    if (stepsL ++ tr).size ≥ stepsR.size then (lhs, la, stepsL ++ tr) else (rhs, ra, stepsR)
  let n := min n steps.size
  let mut out : Array (Nat × Expr × Expr) := #[]
  let mut cur := start
  let mut items := items₀
  for k in [0:n] do
    let st : Interchange.Step := steps[k]?.getD (.swap 0)
    let p := match st with
      | .swap i => i
      | .cancel i _ => i
    let x := items[p]!
    let (words, _) ← Interchange.simulate C.w0 items
    let word := words[p]!
    let objs ← Interchange.objsOf word C.a0
    let (rwPf, sufWord0, items') ← match st with
      | Interchange.Step.swap _ => do
          let y := items[p+1]!
          let some (fst, snd) := Interchange.swapAdj x y
            | throwError "walkSteps: overlapping transposition"
          let (lft, rgt, flipped) :=
            if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
          let iA := lft.pos
          let iM := lft.pos + lft.srcW
          let iR := rgt.pos
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let M ← Interchange.nest (word.extract iM iR) objs[iM]!
          let Z ← Interchange.nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
          let base ← mkAppM ``Interchange.swap_blocks #[A, lft.gen, M, rgt.gen, Z]
          let pf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
          let after := word.extract 0 iA ++ lft.tgtAtoms ++ word.extract iM iR ++
            rgt.tgtAtoms ++ word.extract (iR + rgt.srcW) word.size
          pure (pf, after, (items.set! p fst).set! (p+1) snd)
      | Interchange.Step.cancel _ wit => do
          let y := items[p+1]!
          let A ← Interchange.nest (word.extract 0 x.pos) objs[x.pos]!
          let Z ← Interchange.nest (word.extract (x.pos + x.srcW) word.size) objs[x.pos + x.srcW]!
          let pf ← mkAppM ``Interchange.cancel_block #[A, x.gen, y.gen, wit, Z]
          pure (pf, word, items.extract 0 p ++ items.extract (p+2) items.size)
    let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
      | throwError "walkSteps: slot lemma is not an equation"
    let some mhty ← Interchange.homApp mid | throwError "walkSteps: slot is not a 2-cell"
    let preItems := items.extract 0 p
    let sufItems := items.extract (p+2) items.size
    let (preWords, _) ← Interchange.simulate C.w0 preItems
    let mut preBlks := #[]
    for i in [0:preItems.size] do
      preBlks := preBlks.push (← Interchange.blockOf preWords[i]! C.a0 preItems[i]!)
    let (sufWords, _) ← Interchange.simulate sufWord0 sufItems
    let mut sufBlks := #[]
    for i in [0:sufItems.size] do
      sufBlks := sufBlks.push (← Interchange.blockOf sufWords[i]! C.a0 sufItems[i]!)
    let Pre ← Interchange.chain C.wStart preBlks (mhty.getArg! 2)
    let Post ← Interchange.chain (mhty.getArg! 3) sufBlks C.wStop
    let tgt ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid, Post]]
    out := out.push (p, cur, tgt)
    cur ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid', Post]]
    items := items'
  return out

/-! ### Unfolding and window formation utilities -/

/--
Unfold every `⊗≫` into the `≫`-composite it abbreviates so that the resulting
spine is made of genuinely composable 2-cells and can be re-folded exactly.
This keeps coherence fillers as unfoldable definitions rather than opaque markers.
-/
partial def unfoldBicat (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if x.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
      match ← unfoldDefinition? x with
      | some x' => return .visit (← whnfCore x')
      | none => return .continue
    else
      return .continue)

/--
Flatten on `≫` only. After `unfoldBicat` every factor is a real 2-cell.
-/
partial def compSpine (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    compSpine e.appFn!.appArg! ++ compSpine e.appArg!
  else
    #[e]

/--
Re-fold a run of composable 2-cells, right-nested. Uses `fallbackObj` to construct
`𝟙` when the input is empty.
-/
def foldComp (xs : Array Expr) (fallbackObj : Expr) : MetaM Expr := do
  if xs.isEmpty then
    mkAppM ``CategoryStruct.id #[fallbackObj]
  else
    let mut acc := xs[xs.size - 1]!
    for i in [1:xs.size] do
      acc ← mkAppM ``CategoryStruct.comp #[xs[xs.size - 1 - i]!, acc]
    return acc

/--
Bounded window probe at a single step.

Fast-forwards to step `k` (clamped to available steps), rebuilds the real
`h1 : cur = Pre ≫ mid ≫ Post`, unfolds `⊗≫`, flattens on `≫`, aligns by common
prefix and suffix on each side, isolates the differing window `cw↔tw` within
full `cs↔ts`, and compares full vs window `bicategory` cost with pair-aware
factor reporting `cs↔ts → cw↔tw`. Reports 1-cell width from the window endpoints.

Fail-closed and hardened:

* empty move list → `interchange_window_probe: no steps to probe; goal is already normal`
* requested index is bounded by clamping to last available step
* empty window arrays never indexed; reports empty-window diagnostic
* non-equation goal → `goal is not an equation of 2-cells`
* non-equation slot lemma → `slot lemma is not an equation`
* non-2-cell slot → `slot is not a 2-cell`
* window head/tail not a 2-cell → dedicated diagnostic
-/
elab "interchange_window_probe" nStx:num : tactic => withMainContext do
  let (C, lhs, rhs) ← goalCtxWindowProbe
  let la ← Interchange.collect lhs #[] #[]
  let ra ← Interchange.collect rhs #[] #[]
  let (la', stepsL) ← Interchange.reduceWord la #[] la.size
  let (ra', stepsR) ← Interchange.reduceWord ra #[] ra.size
  let tr ← match ← Interchange.search ra' true 4000 la' 0 #[] with
    | some t => pure t
    | none => throwError "interchange_window_probe: the strict search failed"
  let (start, items₀, steps) :=
    if (stepsL ++ tr).size ≥ stepsR.size then (lhs, la, stepsL ++ tr) else (rhs, ra, stepsR)
  if steps.isEmpty then
    throwError "interchange_window_probe: no steps to probe; goal is already normal"
  let target := min nStx.getNat (steps.size - 1)
  let mut out : Array MessageData := #[]
  let mut cur := start
  let mut items := items₀
  let mut pair : Option (Expr × Expr) := none
  for k in [0:target + 1] do
    let st : Interchange.Step := steps[k]?.getD (.swap 0)
    let p := match st with
      | .swap i => i
      | .cancel i _ => i
    let x := items[p]!
    let (words, _) ← Interchange.simulate C.w0 items
    let word := words[p]!
    let objs ← Interchange.objsOf word C.a0
    let (rwPf, sufWord0, items') ← match st with
      | Interchange.Step.swap _ => do
          let y := items[p+1]!
          let some (fst, snd) := Interchange.swapAdj x y
            | throwError m!"interchange_window_probe: overlapping transposition at {p}"
          let (lft, rgt, flipped) :=
            if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
          let iA := lft.pos
          let iM := lft.pos + lft.srcW
          let iR := rgt.pos
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let M ← Interchange.nest (word.extract iM iR) objs[iM]!
          let Z ← Interchange.nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
          let base ← mkAppM ``Interchange.swap_blocks #[A, lft.gen, M, rgt.gen, Z]
          let pf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
          let after := word.extract 0 iA ++ lft.tgtAtoms ++ word.extract iM iR ++
            rgt.tgtAtoms ++ word.extract (iR + rgt.srcW) word.size
          pure (pf, after, (items.set! p fst).set! (p+1) snd)
      | Interchange.Step.cancel _ wit => do
          let y := items[p+1]!
          let iA := x.pos
          let iZ := x.pos + x.srcW
          let A ← Interchange.nest (word.extract 0 iA) objs[iA]!
          let Z ← Interchange.nest (word.extract iZ word.size) objs[iZ]!
          let pf ← mkAppM ``Interchange.cancel_block #[A, x.gen, y.gen, wit, Z]
          pure (pf, word, items.extract 0 p ++ items.extract (p+2) items.size)
    let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
      | throwError "interchange_window_probe: slot lemma is not an equation"
    let some mhty ← Interchange.homApp mid
      | throwError "interchange_window_probe: slot is not a 2-cell"
    let preItems := items.extract 0 p
    let sufItems := items.extract (p+2) items.size
    let (preWords, _) ← Interchange.simulate C.w0 preItems
    let mut preBlks := #[]
    for i in [0:preItems.size] do
      preBlks := preBlks.push (← Interchange.blockOf preWords[i]! C.a0 preItems[i]!)
    let (sufWords, _) ← Interchange.simulate sufWord0 sufItems
    let mut sufBlks := #[]
    for i in [0:sufItems.size] do
      sufBlks := sufBlks.push (← Interchange.blockOf sufWords[i]! C.a0 sufItems[i]!)
    let Pre ← Interchange.chain C.wStart preBlks (mhty.getArg! 2)
    let Post ← Interchange.chain (mhty.getArg! 3) sufBlks C.wStop
    let tgt ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid, Post]]
    if k == target then
      pair := some (cur, tgt)
    cur ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[mid', Post]]
    items := items'
  let some (curT, tgtT) := pair | throwError "interchange_window_probe: no obligation built"
  let cu ← unfoldBicat curT
  let tu ← unfoldBicat tgtT
  let cs := compSpine cu
  let ts := compSpine tu
  let mut pre : Nat := 0
  while pre < cs.size && pre < ts.size && cs[pre]! == ts[pre]! do pre := pre + 1
  let mut suf : Nat := 0
  while suf < cs.size - pre && suf < ts.size - pre
      && cs[cs.size - 1 - suf]! == ts[ts.size - 1 - suf]! do suf := suf + 1
  let cw := cs.extract pre (cs.size - suf)
  let tw := ts.extract pre (ts.size - suf)
  out := out.push m!"after unfolding `⊗≫`: {cs.size} vs {ts.size} `≫`-factors, common prefix \
{pre}, common suffix {suf} ⟹ WINDOW {cw.size} vs {tw.size}"
  if cw.isEmpty || tw.isEmpty then
    out := out.push m!"window is empty at step {target}: one side's window is empty; \
windowing does not isolate a non-trivial sub-equation here"
    let (_, tCtl) ← timed (tryDischarge (← mkEq (mkNatLit 1) (mkNatLit 1)) (← `(tactic| rfl)))
    out := out.push m!"  [control] trivial `rfl` in this same run: {tCtl} ms"
    for m in out do logInfo m
    return
  let some wsTy ← Interchange.homApp cw[0]!
    | throwError "interchange_window_probe: window head is not a 2-cell"
  let src := wsTy.getArg! 2
  let some weTy ← Interchange.homApp cw[cw.size - 1]!
    | throwError "interchange_window_probe: window tail is not a 2-cell"
  let dst := weTy.getArg! 3
  out := out.push m!"window endpoints: source 1-cell numObjs {← Expr.numObjs src} \
({(Interchange.flatten1 src).size} atoms), target 1-cell numObjs {← Expr.numObjs dst} \
({(Interchange.flatten1 dst).size} atoms)"
  let a0 := (← Interchange.homObjs src).1
  let cwT ← foldComp cw a0
  let twT ← foldComp tw a0
  let full ← tryDischarge (← mkEq curT tgtT) (← `(tactic| bicategory))
  let win ← tryDischarge (← mkEq cwT twT) (← `(tactic| bicategory))
  match full with
  | some (t, n) => out := out.push m!"FULL equation ({cs.size}↔{ts.size} factors): \
bicategory {t} ms, certificate numObjs {n}"
  | none => out := out.push m!"FULL equation: bicategory did not close"
  match win with
  | some (t, n) => out := out.push m!"WINDOW equation ({cw.size}↔{tw.size} factors): \
bicategory {t} ms, certificate numObjs {n}"
  | none => out := out.push m!"WINDOW equation: bicategory attempt did not close; \
window equality is unresolved by this attempt (FULL result reported separately)"
  match full, win with
  | some (tf, nf), some (tw', nw) =>
      out := out.push m!"VERDICT: factors {cs.size}↔{ts.size} → {cw.size}↔{tw.size}, \
wall {tf}→{tw'} ms, certificate {nf}→{nw} objs"
  | _, _ => pure ()
  let (_, tCtl) ← timed (tryDischarge (← mkEq (mkNatLit 1) (mkNatLit 1)) (← `(tactic| rfl)))
  out := out.push m!"  [control] trivial `rfl` in this same run: {tCtl} ms"
  for m in out do logInfo m

/--
Measures `canonicalChain` cost on each side of the current equation.

For each side it reports layer count, bridge wall time, bridge certificate
`numObjs`, and chain `numObjs`. Failures are reported with the exception message
rather than crashing. Accumulates output and logs after restoring state so that
`SavedState.restore` does not roll back the message log.

Fails clearly if the goal is not an equation of 2-cells.
-/
elab "reglue_cost" : tactic => withMainContext do
  let (_, lhs, rhs) ← goalCtxReglue
  let mut out : Array MessageData := #[]
  for (nm, side) in [("LHS", lhs), ("RHS", rhs)] do
    let saved ← saveState
    try
      let ((ch, pf, k), t) ← timed (canonicalChain side false)
      out := out.push m!"{nm}: {k} layer(s) → 1 bridge in {t} ms, bridge certificate numObjs \
{← Expr.numObjs pf}, chain numObjs {← Expr.numObjs ch}"
    catch ex =>
      out := out.push m!"{nm}: canonicalChain FAILED — {ex.toMessageData}"
    saved.restore
  for m in out do logInfo m

/-! ### Window extraction, sampling, and lift -/

/--
Unfold `⊗≫`, flatten on `≫`, and return the aligned window of two terms as
`(prefix, curWindow, tgtWindow, suffix)`. The window is the minimal differing
segment after common prefix and suffix removal.

Empty inputs are handled without indexing: if either spine is empty the
corresponding window is empty.
-/
def windowOf (a b : Expr) : MetaM (Array Expr × Array Expr × Array Expr × Array Expr) := do
  let ca := compSpine (← unfoldBicat a)
  let cb := compSpine (← unfoldBicat b)
  let mut pre : Nat := 0
  while pre < ca.size && pre < cb.size && ca[pre]! == cb[pre]! do
    pre := pre + 1
  let mut suf : Nat := 0
  while suf < ca.size - pre && suf < cb.size - pre
      && ca[ca.size - 1 - suf]! == cb[cb.size - 1 - suf]! do
    suf := suf + 1
  return (ca.extract 0 pre, ca.extract pre (ca.size - suf),
          cb.extract pre (cb.size - suf), ca.extract (ca.size - suf) ca.size)

/--
Window sampling diagnostic.

Walks `n` steps (zero accepted) and samples every `stride` steps, where stride
zero coerces to one. For each sampled step it forms the window via `windowOf`
and tries `bicategory` on the window alone, reporting pair-aware sizes:
window `cw↔tw` of full-current `cs↔ts` with prefix `pre↔pre` and suffix
`suf↔suf` on each side, whether the window closes on its own, whether there
is no window, aggregate timing and size, and largest window as `cw↔tw`.

Bounded and hardened:

* `n = 0` → reports zero steps without indexing the state array
* `stride = 0` → coerces to `1`
* empty window arrays never indexed; reports NO WINDOW
* non-equation goal → deterministic diagnostic with `interchange_window_sample` label
-/
elab "interchange_window_sample" nStx:num strideStx:num : tactic => withMainContext do
  let _ ← goalCtxWindowSample
  let states ← walkSteps nStx.getNat
  let stride := max 1 strideStx.getNat
  let mut out : Array MessageData := #[]
  let mut nSampled : Nat := 0
  let mut nClosed : Nat := 0
  let mut nNoWindow : Nat := 0
  let mut totMs : Nat := 0
  let mut totObjs : Nat := 0
  let mut worstCw : Nat := 0
  let mut worstTw : Nat := 0
  let mut failures : Array Nat := #[]
  for k in [0:states.size] do
    if k % stride != 0 then continue
    let (p, cur, tgt) := states[k]!
    let (pre, cw, tw, suf) ← windowOf cur tgt
    nSampled := nSampled + 1
    if cw.isEmpty || tw.isEmpty then
      nNoWindow := nNoWindow + 1
      out := out.push m!"  step {k} (pos {p}): NO WINDOW (one side's window is empty)"
      continue
    if cw.size > worstCw || (cw.size == worstCw && tw.size > worstTw) then
      worstCw := cw.size
      worstTw := tw.size
    let some wty ← Interchange.homApp cw[0]!
      | continue
    let a0 := (← Interchange.homObjs (wty.getArg! 2)).1
    let cwT ← foldComp cw a0
    let twT ← foldComp tw a0
    let fullCurr := pre.size + cw.size + suf.size
    let fullTgt := pre.size + tw.size + suf.size
    match ← tryDischarge (← mkEq cwT twT) (← `(tactic| bicategory)) with
    | some (t, n) =>
        nClosed := nClosed + 1
        totMs := totMs + t
        totObjs := totObjs + n
        if k < 3 || k + 3 ≥ states.size then
          out := out.push m!"  step {k} (pos {p}): window {cw.size}↔{tw.size} of \
{fullCurr}↔{fullTgt} (prefix {pre.size}↔{pre.size}, suffix \
{suf.size}↔{suf.size}), CLOSED {t} ms / {n} objs"
    | none =>
        failures := failures.push k
        out := out.push m!"  step {k} (pos {p}): window {cw.size}↔{tw.size} of \
{fullCurr}↔{fullTgt} (prefix {pre.size}↔{pre.size}, suffix \
{suf.size}↔{suf.size}) — bicategory attempt did NOT close the window"
  out := out.push m!"SAMPLE: {nSampled} step(s), {nClosed} windowed AND closed, \
{failures.size} window attempts did not close ({failures}), {nNoWindow} with no window; \
largest window {worstCw}↔{worstTw} factors"
  if nClosed > 0 then
    out := out.push m!"  windowed bridges: {totMs} ms and {totObjs} objs in total, \
mean {totMs / nClosed} ms / {totObjs / nClosed} objs"
  for m in out do logInfo m

/--
End-to-end window lift diagnostic at a single step.

Reconstructs step `k` via `walkSteps`, extracts its window, measures:

* Leg 1 and Leg 3: re-association `cur = curFlat` and `tgtFlat = tgt`
  via `rfl`, `Category.assoc`, and unfolded `bicategoricalComp` variants
* Leg 2: window bridge via `bicategory`
* Leg 2b: `congrArg` lift from window equality to full flattened equality,
  reporting build time and whether the lifted type matches `curFlat = tgtFlat`
* Baseline: direct `bicategory` on the real `h1`

Hardened:

* no steps → `interchange_lift_probe: no steps to probe; goal is already normal`
* requested step out of range → \
  `interchange_lift_probe: requested step {k} out of range; only {n} step(s) available`
* empty window → \
  `interchange_lift_probe: window is empty at step {k} (one side's window is empty)`
* window head/tail not a 2-cell → clear diagnostic
* non-equation goal → \
  `interchange_lift_probe: goal is not an equation of 2-cells`
* `congrArg` lift type-check result is reported
-/
elab "interchange_lift_probe" kStx:num : tactic => withMainContext do
  let _ ← goalCtxLiftProbe
  let k := kStx.getNat
  let states ← walkSteps (k + 1)
  if states.isEmpty then
    throwError "interchange_lift_probe: no steps to probe; goal is already normal"
  if k >= states.size then
    throwError m!"interchange_lift_probe: requested step {k} out of range; only \
      {states.size} step(s) available"
  let (p, cur, tgt) := states[k]!
  let (pre, cw, tw, suf) ← windowOf cur tgt
  if cw.isEmpty || tw.isEmpty then
    throwError m!"interchange_lift_probe: window is empty at step {k} (one side's window is empty)"
  let some wty ← Interchange.homApp cw[0]!
    | throwError "interchange_lift_probe: window head is not a 2-cell"
  let a0 := (← Interchange.homObjs (wty.getArg! 2)).1
  let curF ← foldComp (pre ++ cw ++ suf) a0
  let tgtF ← foldComp (pre ++ tw ++ suf) a0
  let mut out : Array MessageData :=
    #[m!"step {k} (pos {p}): window {cw.size}↔{tw.size}, prefix {pre.size}, suffix {suf.size}"]
  for (nm, a, b) in [("LEG 1  cur = curFlat", cur, curF),
                     ("LEG 3  tgtFlat = tgt", tgtF, tgt)] do
    let mut got := false
    for (tn, stx) in [("rfl", ← `(tactic| rfl)),
                      ("simp only [Category.assoc]",
                        ← `(tactic| simp only [Category.assoc])),
                      ("simp only [bicategoricalComp, Category.assoc]",
                        ← `(tactic| simp only [CategoryTheory.bicategoricalComp,
                          Category.assoc]))] do
      unless got do
        match ← tryDischarge (← mkEq a b) stx with
        | some (t, n) =>
            got := true
            out := out.push m!"  {nm}: `{tn}` in {t} ms, {n} objs"
        | none => pure ()
    unless got do
      out := out.push m!"  {nm}: NOT closed by any re-association tactic"
  let cwT ← foldComp cw a0
  let twT ← foldComp tw a0
  match ← tryDischarge (← mkEq cwT twT) (← `(tactic| bicategory)) with
  | none =>
      out := out.push m!"  LEG 2: window bridge did not close"
  | some (t2, n2) =>
      out := out.push m!"  LEG 2  window bridge: bicategory {t2} ms, {n2} objs"
      let preT ← foldComp pre a0
      let sufObj := (← Interchange.homObjs (wty.getArg! 2)).1
      let motive ← withLocalDeclD `x (← inferType cwT) fun x => do
        let body ← foldComp (pre ++ #[x] ++ suf) sufObj
        mkLambdaFVars #[x] body
      let wpf ← mkFreshExprSyntheticOpaqueMVar (← mkEq cwT twT)
      let t0 ← IO.monoMsNow
      let lifted ← mkCongrArg motive wpf
      let t1 ← IO.monoMsNow
      let liftedTy ← inferType lifted
      let ok ← isDefEq liftedTy (← mkEq curF tgtF)
      out := out.push m!"  LEG 2b congrArg lift: built in {t1 - t0} ms, type matches \
`curFlat = tgtFlat`: {ok}"
      let _ := preT
  match ← tryDischarge (← mkEq cur tgt) (← `(tactic| bicategory)) with
  | some (t, n) =>
      out := out.push m!"  BASELINE direct `bicategory` on the real h1: {t} ms, {n} objs"
  | none => out := out.push m!"  BASELINE: direct bicategory did not close"
  for m in out do logInfo m

end CategoryTheory.Normalize

end
