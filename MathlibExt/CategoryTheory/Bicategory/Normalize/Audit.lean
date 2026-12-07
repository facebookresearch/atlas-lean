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
# Normalize.Audit — layer census and stall diagnostics for bicategorical normalization

`normalize_layers` reports the raw three-way census (structural,
functor-constraint, generator) for each side of a 2-cell equation.
`normalize_audit` runs the full stall report without constructing a proof:
* layer census (structural / functor-constraint / generator top-level factors),
* interchange layer (raw generator words, after inverse-pair cancellation,
  strict vs non-strict permutation search and verdict),
* functor layer (`LiftHom₂` probe with three-valued `LiftVerdict`
  yes / no / budget, heartbeat / budget distinction, verdict),
* constraint blocks (candidate count, endpoint-class representatives,
  verdict for `canonicalize_blocks`),
* `WHAT THIS GOAL NEEDS` combination.

Diagnostics are read-only: they log via `logInfo` and never assign or alter
the goal, never emit a proof term, and are therefore sound in the kernel
sense. The heartbeat / budget distinction ensures exhaustion is reported as
UNKNOWN rather than as a genuine refutation.

`carrier_synonyms` is the root-cause detector for two-synonyms-one-carrier
designs: it reports poisoned applications whose argument types are carrier
synonyms defeq only at DEFAULT transparency.

`defeq_why` names the mechanism behind a defeq failure: transparency level,
instance-only difference, congr-one applicability, relaxed guard, mechanism
classification, and ordered cure ladder.

The commands are read-only diagnostics for the normalizer in
`Normalize/Blocks.lean`.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory
open Mathlib.Tactic.FunctorCoherence

/-! ### The census -/

/-- Split the head-constant census of one side three ways. -/
def census (e : Expr) : MetaM (Nat × Nat × Nat) := do
  let mut b := 0
  let mut f := 0
  let mut g := 0
  for x in flattenComp e do
    match ← kindOf x with
    | .bicat => b := b + 1
    | .functor => f := f + 1
    | .gen => g := g + 1
  return (b, f, g)

/-- Whether a cell lifts — **three-valued**, because the two failure modes
are different claims. -/
inductive LiftVerdict where
  /-- the `Lift*` instances decomposed the cell. -/
  | yes
  /-- instance search finished and found no lifting: the cell really is
  outside the vocabulary. -/
  | no
  /-- instance search hit `functorCoherence.searchHeartbeats` and was cut
  off: **unknown**. -/
  | budget
  deriving BEq, Inhabited

/-- Did this exception come from the heartbeat cap rather than from a
genuine failure? -/
def isBudgetException (ex : Exception) : CoreM Bool := do
  let m := (← ex.toMessageData.toString)
  let hb := (m.splitOn "maximum number of heartbeats").length
  let tmo := (m.splitOn "(deterministic) timeout").length
  return hb > 1 || tmo > 1

/-- Can `functor_coherence` see this cell at all?

⚠️ Two hazards here, both measured, both of them the `probe_lifts` defect
in miniature — this predicate is *designed* to be called on cells that do
not lift.

1. **The instance-search bound reads `functorCoherence.searchHeartbeats`
   rather than removing it.**  It used to pass `0`.  An unbounded search on
   a cell that does not lift does not fail, it hangs; the same `0` on
   `functor_coherence` itself cost `k5` ~31 min and no output.  Reading the
   option rather than hardcoding a cap also means this can never disagree
   with `functor_coherence` about what "liftable" means, which is the whole
   point of the predicate.
2. **Hitting the cap is reported as `budget`, not as `no`.**  Measured on
   `(λ_ (𝟙 a ≫ f)).hom = (λ_ (𝟙 a ≫ f)).hom`: at the default cap the answer
   is `yes`; at `set_option functorCoherence.searchHeartbeats 1` the *first*
   version of this fix reported "LHS lifts: false … a side contains a 2-cell
   that is not constraint data", which is a **wrong diagnosis** rather than a
   timeout.  Bounding a diagnostic without distinguishing "the search said no"
   from "the search ran out" trades a hang for a lie, and a lie is worse: a
   hang is obviously a non-answer. -/
def liftsCell (e : Expr) : TacticM LiftVerdict := do
  withOptions (fun o => ((synthInstance.maxHeartbeats.set
      (synthInstance.maxSize.set o 8192)
        (functorCoherence.searchHeartbeats.get o)).setBool
          `backward.isDefEq.respectTransparency false)) do
    tryCatch
      (do Term.withoutErrToSorry do
            let stx ← Term.exprToSyntax e
            let _ ← Term.elabTerm (← `(lift₂ $stx)) none
            Term.synthesizeSyntheticMVarsNoPostponing
          pure LiftVerdict.yes)
      (fun ex => return if ← isBudgetException ex then .budget else .no)

/-- Raw three-way census of both sides. -/
elab "normalize_layers" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "normalize_layers: goal is not an equation"
  for (nm, side) in [("LHS", lhs), ("RHS", rhs)] do
    let (b, f, g) ← census side
    logInfo m!"{nm}: {b} structural, {f} functor-constraint, {g} generator \
      (top-level factors)"

/-- The full stall report. -/
def auditReport : TacticM MessageData := withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | return m!"not an equation of 2-cells"
  let mut out := m!""
  -- 1. census
  let (lb, lf, lg) ← census lhs
  let (rb, rf, rg) ← census rhs
  out := out ++ m!"LAYER CENSUS (top-level factors)" ++ Format.line
  out := out ++ m!"  LHS: {lb} structural, {lf} functor-constraint, \
    {lg} generator" ++ Format.line
  out := out ++ m!"  RHS: {rb} structural, {rf} functor-constraint, \
    {rg} generator" ++ Format.line
  -- 2. what `interchange` computes
  let mut interVerdict := m!"n/a"
  try
    let la ← Interchange.collect lhs #[] #[]
    let ra ← Interchange.collect rhs #[] #[]
    let (la', _) ← Interchange.reduceWord la #[] la.size
    let (ra', _) ← Interchange.reduceWord ra #[] ra.size
    out := out ++ m!"INTERCHANGE LAYER" ++ Format.line
    out := out ++ m!"  raw generator words: {la.size} vs {ra.size}" ++
      Format.line
    out := out ++ m!"  after inverse-pair cancellation: {la'.size} vs \
      {ra'.size}" ++ Format.line
    if la'.size != ra'.size then
      interVerdict :=
        m!"STALLS at the census ({la'.size} vs {ra'.size} generators). \
        Either a constraint cell is spelled two ways (run \
        `canonicalize_blocks`), or an inverse pair is separated by a \
        non-commuting layer, or the two sides genuinely differ."
    else
      let strict ← Interchange.search ra' true 400 la' 0 #[]
      let loose ← Interchange.search ra' false 400 la' 0 #[]
      out := out ++ m!"  permutation search: strict {strict.isSome}, \
        non-strict {loose.isSome}" ++ Format.line
      if strict.isSome || loose.isSome then
        interVerdict :=
          m!"APPLIES — `interchange` should close this (or reduce it to a \
          coherence bridge)."
      else
        interVerdict :=
          m!"UNKNOWN — the generator counts agree, but no sequence was \
          found within the bounded strict/non-strict search (fuel 400). \
          Search exhaustion does not refute a relating sequence."
  catch ex =>
    interVerdict := m!"could not be analysed: {ex.toMessageData}"
  out := out ++ m!"  verdict: {interVerdict}" ++ Format.line
  -- 3. functor layer
  let ll ← liftsCell lhs
  let rl ← liftsCell rhs
  let say : LiftVerdict → String
    | .yes => "yes"
    | .no => "no"
    | .budget => "UNKNOWN (search hit functorCoherence.searchHeartbeats)"
  out := out ++ m!"FUNCTOR LAYER (Gurski 2.4.2)" ++ Format.line
  out := out ++ m!"  LHS lifts: {say ll}, RHS lifts: {say rl}" ++ Format.line
  let fVerdict :=
    if ll == .yes && rl == .yes then
      m!"APPLIES — `functor_coherence` should close this."
    else if ll == .budget || rl == .budget then
      m!"UNKNOWN — instance search was cut off by \
      `functorCoherence.searchHeartbeats`, so this is a BUDGET result and \
      not a verdict. Raise the option and re-run before concluding \
      anything; the default is tuned for `functor_coherence`'s own call \
      sites, not for arbitrary goals."
    else
      m!"DOES NOT APPLY — a side contains a 2-cell that is not constraint \
      data, so the goal is outside the constraint vocabulary. This is the \
      check to run BEFORE concluding coherence should work."
  out := out ++ m!"  verdict: {fVerdict}" ++ Format.line
  -- 4. what the canonicaliser would do
  let cands ← collectBlocks lhs rhs
  let reps ← chooseReps cands
  out := out ++ m!"CONSTRAINT BLOCKS" ++ Format.line
  out := out ++ m!"  {cands.size} candidate blocks, {reps.size} endpoint \
    classes with a representative" ++ Format.line
  if reps.isEmpty then
    out := out ++ m!"  verdict: `canonicalize_blocks` has nothing to do." ++
      Format.line
  else
    out := out ++ m!"  verdict: `canonicalize_blocks` will rewrite towards \
      {reps.size} representative(s); run it before `interchange`." ++
        Format.line
  -- 5. the combination
  let need :=
    if ll == .yes && rl == .yes then m!"functor coherence alone"
    else if lf + rf == 0 then
      m!"coherence + interchange (no pseudofunctor constraint present)"
    else
      m!"ALL THREE — coherence, interchange and functor coherence. The \
      intended route is `canonicalize_blocks` (functor layer, block-wise) \
      then `interchange` (trace layer), which is what `bicat_normalize` \
      runs."
  return out ++ m!"WHAT THIS GOAL NEEDS: {need}"

/-- **Which of the three layers does this goal need, and where does it
stall?**  Emits no proof. See the module docstring. -/
elab "normalize_audit" : tactic => withMainContext do
  logInfo (← auditReport)

/-! ### Carrier synonyms — the ROOT CAUSE detector

Most of this project's sightings of the defeq trap share one cause, and
nobody named it until it had been hit ten times: a **two-synonyms-one-carrier**
design.

    def Vtx : Type u := G.obj        -- Free/Bicategory.lean
    def Gen : Type u := G.obj        -- Free/TwoCategory.lean
    abbrev Str (a b : Gen G) := Quiver.Path a b

`Str G a b` is therefore indexed by `Gen G` while the ambient bicategory is on
`Vtx G`.  Both are plain `def`s for the same carrier, so they are defeq only
at DEFAULT transparency — and consequently **`Str G a b` applied to `Vtx G`-
typed objects is not type-correct at `instances` transparency, so every goal
mentioning such a term is poisoned for `kabstract`**, which is `rw`'s
type-correctness gate.

That is also why hoisting into a standalone lemma only half-works: a hoisted
statement that still writes `p : Str G a b` carries the poison in with it.

`carrier_synonyms` finds this.  **It reports a CONDITION, not a diagnosis** —
see the correction below.  The criterion is sharp: two syntactically distinct
*type-valued* subterms that are defeq at DEFAULT but **not** at REDUCIBLE
transparency.  Reducibly-defeq synonyms (`abbrev`) are benign and are
deliberately not reported — they are exactly the ones the matcher already sees
through. -/

/-- One poisoned application: `head`'s argument `idx` was expected to have
type `expected` but the argument supplied has type `actual`, and the two are
defeq only at DEFAULT transparency. -/
structure Poisoned where
  /-- Head constant of the application whose argument types are synonyms. -/
  head : Name
  /-- Index of the poisoned argument in the application. -/
  idx : Nat
  /-- Expected type of the argument from the constant's type. -/
  expected : Expr
  /-- Actual type supplied at the call site, defeq at DEFAULT only. -/
  actual : Expr

/-- Scan `root` for applications whose ARGUMENT TYPES are carrier synonyms of
the expected ones.

This — not a scan for two synonyms both occurring as subterms — is the right
test, and the difference is why a first version reported "none" on exactly the
configuration it was built to find.  In the motivating case **`Gen G` does not
occur in the goal at all**: the hypotheses read `x y : Vtx G` and
`p : Str G x y`, and `Gen G` appears only in `Str`'s *signature*.  The poison
is the mismatch between an argument's expected and actual type, which is
exactly what `kabstract` type-checks and refuses. -/
def poisonedApps (root : Expr) : MetaM (Array Poisoned) := do
  let r ← IO.mkRef (#[] : Array Poisoned)
  root.forEach fun x => do
    unless x.hasLooseBVars do
      if let .const n _ := x.getAppFn then
        let args := x.getAppArgs
        let mut ft ← (do pure (← inferType x.getAppFn)) <|> pure (mkSort 0)
        for i in [0:args.size] do
          let ft' ← (do pure (← whnf ft)) <|> pure ft
          match ft' with
          | .forallE _ dom body _ =>
              let a := args[i]!
              unless a.hasLooseBVars do
                if let some actual ←
                    (do pure (some (← inferType a))) <|> pure none then
                  unless dom == actual do
                    let isTy ←
                      (do pure (← whnfR (← inferType dom)).isSort) <|>
                        pure false
                    if isTy then
                      let red ← withNewMCtxDepth
                        (withTransparency .reducible (isDefEq dom actual))
                      unless red do
                        let dflt ← withNewMCtxDepth
                          (withTransparency .default (isDefEq dom actual))
                        if dflt then
                          unless (← r.get).any
                              (fun q => q.head == n && q.idx == i) do
                            r.modify (·.push { head := n, idx := i,
                                               expected := dom,
                                               actual := actual })
              ft := body.instantiate1 a
          | _ => break
  r.get

/-- **The root-cause detector.**  Reports every application in the goal or in
a hypothesis type whose argument was expected at one synonym for a carrier and
supplied at another.

A hit means the goal is poisoned for `rw` / `kabstract` **no matter what
transparency option you set** — the `set_option` relaxes `isDefEq`, and
`kabstract`'s type-correctness check is a separate gate.  The fix is
structural, and it is rung 3 of `defeq_why`'s ladder: re-index the family by
the OUTER synonym. -/
elab "carrier_synonyms" : tactic => withMainContext do
  let mut roots := #[← instantiateMVars (← (← getMainGoal).getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      roots := roots.push (← instantiateMVars d.type)
  let mut hits : Array Poisoned := #[]
  for r in roots do
    for q in ← poisonedApps r do
      unless hits.any (fun z => z.head == q.head && z.idx == q.idx) do
        hits := hits.push q
  if hits.isEmpty then
    logInfo m!"carrier_synonyms: none.  No application here supplies an \
      argument at a different synonym for the carrier its head expects."
  else
    logInfo m!"carrier_synonyms: {hits.size} POISONED APPLICATION(S) — a \
      CONDITION, not a diagnosis. `kabstract` refuses only when THE \
      ABSTRACTED OCCURRENCE ITSELF sits in a poisoned position; a goal can \
      contain many of these and still rewrite fine. Rule out an \
      associativity mismatch (`reassoc_of%`, `slice_lhs`/`slice_rhs`, the \
      `_assoc` form) BEFORE concluding that the cure is structural."
    for q in hits do
      logInfo <|
        m!"  `{q.head}` argument #{q.idx}: expected" ++ indentExpr q.expected
          ++ m!"\nbut supplied at" ++ indentExpr q.actual
    logInfo m!"IF AND ONLY IF a `rw` here fails and rung 3 (associativity) \
      has been ruled out, the cure is structural and fixes every affected \
      goal at once: RE-INDEX THE FAMILY BY THE OUTER SYNONYM. Make the \
      family take arguments of the type the ambient structure already uses, \
      and let the other name appear only in the family's BODY — the outer \
      application is then type-correct at every transparency and the inner \
      name hides where `instances` transparency never looks. Hoisting into a \
      standalone lemma fixes these one at a time and INHERITS the poison if \
      the hoisted statement still mentions the inner name."

/-! ### `defeq_why` -/

private def transparencyReport (a b : Expr) :
    MetaM (Option String) := do
  for (nm, md) in [("reducible", TransparencyMode.reducible),
      ("instances", .instances), ("default", .default), ("all", .all)] do
    if ← withNewMCtxDepth (withTransparency md (isDefEq a b)) then
      return some nm
  return none

/-- Same head and arity, with at least one *explicit* differing argument —
i.e. the two terms differ under a single outer congruence layer, which is the
precondition for `congr 1`. -/
private def congrOneApplies (a b : Expr) : MetaM Bool := do
  unless a.getAppFn == b.getAppFn do return false
  let aa := a.getAppArgs
  let ba := b.getAppArgs
  unless aa.size == ba.size && aa.size > 0 do return false
  let fty ← inferType a.getAppFn
  forallBoundedTelescope fty aa.size fun xs _ => do
    if xs.size != aa.size then return false
    for i in [0:aa.size] do
      unless aa[i]! == ba[i]! do
        let d ← xs[i]!.fvarId!.getDecl
        if d.binderInfo == .default then return true
    return false

/-- Are the two applications the same head, differing only in
instance-implicit arguments? -/
private def instanceOnlyDiff (a b : Expr) : MetaM Bool := do
  unless a.getAppFn == b.getAppFn do return false
  let aa := a.getAppArgs
  let ba := b.getAppArgs
  unless aa.size == ba.size do return false
  let fty ← inferType a.getAppFn
  forallBoundedTelescope fty aa.size fun xs _ => do
    if xs.size != aa.size then return false
    for i in [0:aa.size] do
      unless aa[i]! == ba[i]! do
        let d ← xs[i]!.fvarId!.getDecl
        unless d.binderInfo == .instImplicit do return false
    return true

/-- **Name the mechanism.**  Reports the transparency at which the two terms
become definitionally equal, whether their difference is confined to instance
arguments, and which of the four known defeq-but-not-syntactic mechanisms that
combination indicates. -/
elab "defeq_why " a:term ", " b:term : tactic => withMainContext do
  let ea ← Term.elabTerm a none
  let eb ← Term.elabTerm b none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ea ← instantiateMVars ea
  let eb ← instantiateMVars eb
  if ea == eb then
    logInfo m!"defeq_why: the two terms are SYNTACTICALLY equal. A rewriter \
      that fails here is failing for some other reason (wrong occurrence, \
      motive not type-correct)."
    return
  let lvl ← transparencyReport ea eb
  let instOnly ← instanceOnlyDiff ea eb
  let congrOne ← congrOneApplies ea eb
  let relaxed ← withOptions (fun o =>
      o.setBool `backward.isDefEq.respectTransparency false) do
    withNewMCtxDepth (isDefEq ea eb)
  logInfo m!"defeq_why: first transparency at which they agree: {lvl}"
  logInfo m!"difference confined to instance-implicit arguments: {instOnly}"
  logInfo m!"differs under a single outer application (so `congr 1` \
    applies): {congrOne}"
  logInfo m!"agree with `backward.isDefEq.respectTransparency false`: \
    {relaxed}"
  let mech : MessageData :=
    match lvl with
    | none =>
        if relaxed then
          m!"MECHANISM 1/3 (TRANSPARENCY-GUARDED INSTANCE SEARCH). Not defeq \
          under the normal guard, but defeq once the guard is off."
        else
          m!"NOT DEFEQ at any transparency. This is not a spelling problem; \
          you need a proof, not a rewrite."
    | some "reducible" =>
        m!"REDUCIBLY defeq, so this is a KEYING failure, not a transparency \
        one: `simp`/`rw` match at `instances` transparency, which subsumes \
        `reducible`, and the discrimination-tree key of your lemma simply \
        does not match the site."
    | some "instances" =>
        if instOnly then
          m!"MECHANISM 1 or 5 (INSTANCE PATH). Same head, difference \
          confined to instance-implicit arguments: two synthesis routes \
          produced two spellings of one instance. If the symptom is a `simp` \
          lemma reported UNUSED on a goal that visibly contains its \
          left-hand side, it is mechanism 5 — an instance carried inside a \
          term, `eqToHom` being the usual culprit."
        else
          m!"MECHANISM 3 (INSTANCE-DEPENDENT UNFOLDING). They agree once \
          instances unfold, but the difference is not confined to instance \
          arguments — typically a `Category` instance on a hom-type feeding \
          a projection."
    | some "default" =>
        m!"MECHANISM 2 or 4 (PLAIN `def` UNFOLDING, or a non-`reducible` \
        `rfl`). Defeq only at DEFAULT transparency, which `simp`'s matcher \
        never uses."
    | some m =>
        m!"They agree only at transparency `{m}`."
  logInfo m!"MECHANISM: {mech}"
  -- The ordered cure ladder. Cheapest first, and the first rung is one line
  -- with no restatement at all, so it is almost always the right thing to try.
  let mut cures : Array MessageData := #[]
  if lvl == some "reducible" then
    cures := cures.push
      m!"1. `exact` an abstract lemma whose objects are variables — or find \
      the site yourself and `isDefEq` towards it (what `push_app` does). The \
      transparency `set_option` is IRRELEVANT here: the terms already agree \
      reducibly, so relaxing the guard changes nothing."
    cures := cures.push
      m!"2. `show` / `refine … ?_` DO work at this level, because they unify \
      at reducible transparency. They are available here and only here — do \
      not carry the habit to the deeper mechanisms."
  else
    if relaxed then
      cures := cures.push
        m!"1. **`set_option backward.isDefEq.respectTransparency false`** — \
        one line, no restatement, and it clears this whole class. Mathlib's \
        own `CategoryTheory/Bicategory/Coherence.lean` sets exactly this on \
        `normalize_naturality`, so it is sanctioned practice in this area \
        rather than a hack; it is also the switch that unlocked \
        `functor_coherence` in this development. Scope it with `set_option … \
        in` on the declaration, or file-wide, or inside your tactic's own \
        `withOptions` (which does not leak to callers). THE MEASURED CASE: \
        `Free/Normalize.lean`, where `Ladder`'s indices are `Gen G` while the \
        bicategory is on `Vtx G` — both plain `def`s for the same thing — so \
        every `induction` over a `Ladder` puts `Gen G` fvars inside `Vtx G`-\
        headed terms and `simp`/`rw` then refuse, reporting that the rewrite \
        is not type-correct at `instances` transparency. SCOPE — NECESSARY \
        BUT NOT SUFFICIENT FOR `rw`. It relaxes `isDefEq`, so it cures \
        `simp`'s motive construction and unification in `exact`. It does not \
        by itself cure `rw`: `kabstract`'s type-correctness check is a \
        SEPARATE GATE from `isDefEq`, so a goal can be unblocked for `simp` \
        and still reject `rw`, and the fallback to `exact` (rung 5) may be \
        needed. It does NOT fix instance synthesis for a syntax-directed \
        class: `BicategoricalCoherence (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (𝟙 X ≫ 𝟙 Y ≫ 𝟙 X)` \
        with X and Y defeq-but-not-syntactic still fails with the option set \
        file-wide, because no instance matches structurally in the first \
        place rather than a defeq check being refused."
    if congrOne && lvl == some "default" then
      cures := cures.push
        m!"2. `congr 1` — peels the single outer application layer and closes \
        the remainder at DEFAULT transparency. Found on a `rw [bridge]` \
        whose trailing `rfl` could not finish because a named composite \
        adjunction IS an `Adjunction.comp₃` definitionally but not \
        syntactically. (NOT `congr 1` on an `HEq`, which is a recorded dead \
        end — it strands index equalities in sibling goals.)"
    else
      cures := cures.push
        m!"2. `congr 1` does NOT apply: the difference is not under a single \
        outer application, so peeling one layer will not reach it."
    cures := cures.push
      m!"3. **CHECK FOR AN ASSOCIATIVITY MISMATCH FIRST — it is a DIFFERENT \
      AXIS from defeq-vs-syntactic, and it is cheaper than anything below \
      it.** The pattern `X ≫ Y` will not match a goal that reads \
      `X ≫ (Y ≫ Z)`, and that has nothing to do with transparency. Try \
      `rw [reassoc_of% h]`, `slice_lhs` / `slice_rhs`, or the `_assoc` form \
      of the lemma. MEASURED, and the reason this rung exists: a goal on \
      which `carrier_synonyms` reports FOURTEEN poisoned applications is \
      closed by one `reassoc_of%`, with no type changed and no refactor \
      performed — the four cases that motivated the structural cure below \
      were ordinary associativity all along. This has bitten twice: also on \
      `@[reassoc (attr := simp)]` lemmas where only the `_assoc` form fires \
      because the goal associates the other way."
    cures := cures.push
      m!"4. **RE-INDEX THE FAMILY BY THE OUTER SYNONYM** — the structural \
      cure, and the only one that fixes the whole class at once. ONLY AFTER \
      RUNG 3 HAS BEEN RULED OUT: poisoned applications in a goal do NOT by \
      themselves stop `rw`. Applies when the goal mentions an indexed family \
      applied to objects of a DIFFERENT synonym for the same carrier: \
      `Str G a b` is indexed by `Gen G` while the ambient bicategory is on \
      `Vtx G`, both plain `def`s for `G.obj`, so `Str G a b` at `Vtx G`-\
      typed objects is itself not type-correct at `instances` transparency \
      and every goal mentioning it is a candidate for `kabstract` trouble — \
      though `kabstract` refuses only when THE ABSTRACTED OCCURRENCE ITSELF \
      sits in a poisoned position, not merely when the goal contains poisoned \
      applications elsewhere. Make the family take arguments of the type the \
      ambient structure uses, with the other name only in the BODY. Run \
      `carrier_synonyms` to find out whether this is your case — it names \
      the head, the argument index and both types."
    cures := cures.push
      m!"5. `exact` a lemma stated generically and let elaboration do the \
      unfolding at default transparency. The fallback for `rw` when rung 1 \
      does not clear `kabstract`. CAVEAT: this does NOT help when the failure \
      is inside `simp`'s own motive construction — restating as `exact` \
      cannot reach a motive `simp` is building — and that is exactly the case \
      where rung 1 is the only cure."
    cures := cures.push
      m!"6. Hoist the step into a standalone lemma with correctly-typed \
      binders and discharge with a single `exact`. In `Free/Normalize.lean` \
      that turned two otherwise immovable inductive goals into one-liners \
      (`inclusionLadder_vcomp_cons`, `normIso_prefix_comp`). CAVEAT: hoisting \
      fixes one goal at a time and INHERITS the poison if the hoisted \
      statement still writes the inner synonym — rung 4 is the fix that \
      scales."
    cures := cures.push
      m!"NOT a cure at any of these rungs: `show` and `refine … ?_`. Both \
      unify at REDUCIBLE transparency and cannot bridge a gap that only \
      closes deeper."
    cures := cures.push
      m!"IF NONE OF THESE FIT, check the two failure modes that are not about \
      transparency at all: (a) ASSOCIATIVITY — rung 3, and the one most often \
      mistaken for a deep problem; (b) a lemma whose proof arguments occur \
      only under `congrArg` (`eqToHom (congrArg f h)`) cannot be matched AT \
      ALL, because proof irrelevance leaves `h` unassigned — take the proofs \
      as bare arguments instead."
  let mut roots := #[← instantiateMVars (← (← getMainGoal).getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      roots := roots.push (← instantiateMVars d.type)
  let mut hits : Array Poisoned := #[]
  for r in roots do
    for q in ← poisonedApps r do
      unless hits.any (fun z => z.head == q.head && z.idx == q.idx) do
        hits := hits.push q
  unless hits.isEmpty do
    logInfo m!"CONDITION PRESENT (not a diagnosis): {hits.size} poisoned \
      application(s) in this goal; run `carrier_synonyms` for the detail. \
      This is a two-synonyms-one-carrier design. It matters ONLY IF a `rw` \
      here fails AFTER you have ruled out an associativity mismatch (rung \
      3) — poisoned applications do not by themselves stop `rw`, and a goal \
      with fourteen of them has been closed by one `reassoc_of%`. If rung 3 \
      is genuinely not the problem, the cure is structural: rung 4."
  logInfo m!"CURES, cheapest first:"
  for c in cures do logInfo c

end CategoryTheory.Normalize

end
