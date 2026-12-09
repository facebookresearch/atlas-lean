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

public import Lean.Elab.Tactic.Basic
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Interchange audit — diagnostic trace equivalence for bicategory coherence

Structural cells generate coherence preserving generator order. Interchange
commutes adjacent layers with disjoint whiskering: `f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ`.
Modulo coherence a 2-cell is generator layers; modulo coherence+interchange a
Mazurkiewicz trace over disjointness independence.

Diagnostic only: inspects both sides, reports identical order (use `bicategory`),
equal up to interchange (use `whisker_exchange`), or not trace-equivalent.
No proof emission; proof lives in `Interchange.Prove`.

Limitations: this is a lossy symbol/depth census, even for atomic-width
whiskering. Constant arguments are omitted and free-variable hashes are
truncated, so distinct generators can share a census entry. Composite or
width-changing whiskering also makes depth differ from strand intervals.
Endpoint transports are outside scope. The tactic only logs and never proves
the original equation.
-/

namespace CategoryTheory.Interchange

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

/-- A generator layer: head symbol, left-whisker depth, right-whisker extent.

`leftDepth` and `rightDepth` count `whiskerLeft` / `whiskerRight` wrappings.
They are depth-level census values, rather than typed strand intervals. The
head symbol also omits constant arguments and truncates free-variable hashes,
so census equality does not identify the original generator expressions. -/
public structure Layer where
  /-- Head constant of the generator. -/
  head : Name
  /-- Left whisker depth (count of `whiskerLeft`). -/
  leftDepth : Nat
  /-- Right whisker depth (count of `whiskerRight`). -/
  rightDepth : Nat
  deriving Inhabited

public meta instance : BEq Layer where
  beq a b := a.head == b.head && a.leftDepth == b.leftDepth && a.rightDepth == b.rightDepth


public meta instance : ToString Layer where
  toString l := s!"{l.head}@L{l.leftDepth}R{l.rightDepth}"

/-- Split a term at top-level `≫` (`CategoryStruct.comp`). -/
public meta partial def splitComp (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    splitComp e.appFn!.appArg! ++ splitComp e.appArg!
  else
    #[e]

/-- Peel `f ◁ _` and `_ ▷ g` wrappers, counting depth.

Returns the core subexpression together with accumulated left and right depths.
`l`/`r` are the incoming depths (normally `0`). -/
public meta partial def peel (e : Expr) (l r : Nat) : Expr × Nat × Nat :=
  if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    peel e.appArg! (l + 1) r
  else if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    peel (e.appFn!.appArg!) l (r + 1)
  else
    (e, l, r)

/-- Heads that mark a factor as purely structural.

`BicategoricalCoherence.iso` is included because unfolding `bicategoricalComp`
or `bicategoricalIsoComp` can leave the synthesized coherence filler as a bare
factor; treating that filler as a generator would make this census disagree with
`Normalize.Blocks`.  Endpoint transports remain visible to the default collector
and are handled only by an opt-in transport-aware collector elsewhere. -/
public meta def structuralHeads : Array Name :=
  #[``Iso.refl, ``Iso.trans, ``Iso.symm, ``Bicategory.associator,
    ``Bicategory.leftUnitor, ``Bicategory.rightUnitor,
    ``Bicategory.whiskerLeftIso, ``Bicategory.whiskerRightIso,
    ``CategoryStruct.id, ``BicategoricalCoherence.iso]

/-- Is this factor built only from structural cells?

This head-level classification is diagnostic. Before normalization, a compound
Iso constructor can also contain non-structural generators. It does not inspect
arguments and is not a proof that an arbitrary input factor is structural.
The proof-producing replay must still establish the original typed equation. -/
public meta def isStructural (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5 then e.appArg! else e
  let (core, _, _) := peel e 0 0
  match core.getAppFn with
  | .const n _ => structuralHeads.contains n
  | _ => false

/-- Classify one side of an equation into its generator layers. -/
public meta def layers (e : Expr) : Array Layer := Id.run do
  let mut out := #[]
  for f in splitComp e do
    if isStructural f then
      continue
    let f := if f.isAppOfArity ``Iso.hom 5 || f.isAppOfArity ``Iso.inv 5 then f.appArg! else f
    let (core, l, r) := peel f 0 0
    let nm := match core.getAppFn with
      | .const n _ => n
      | .fvar id => (`fvar).appendAfter (toString (id.name.hash % 1000))
      | _ => `unknown
    out := out.push { head := nm, leftDepth := l, rightDepth := r }
  return out

/-- Two layers commute under interchange when their whiskering positions are
distinct at depth granularity. This defines independence for the abstract
census; it does not inspect typed endpoints, generator arguments or strand
widths, and does not certify interchange of the original generators. -/
public meta def commutes (x y : Layer) : Bool :=
  x.leftDepth != y.leftDepth

/-- Are the two layer sequences equal as Mazurkiewicz traces at depth
granularity?

Bubbles `b` into `a`'s order using only permitted (disjoint) adjacent
transpositions under `commutes`.  Returns `false` when the multisets differ or
a required hop would cross a non-commuting pair. This compares the abstract
lossy census only; it is not a certificate for the original equation, even
when the whiskering widths are atomic. -/
public meta def traceEq (a b : Array Layer) : Bool :=
  if a.size != b.size then false else go a.toList b.toList
where
  go : List Layer → List Layer → Bool
    | [], [] => true
    | x :: xs, ys =>
      match ys.findIdx? (· == x) with
      | none => false
      | some k =>
        if (ys.take k).all (commutes x) then
          go xs (ys.eraseIdx k)
        else
          false
    | _, _ => false

/-- Diagnostic: report both sides' generator sequences and whether they agree up
to interchange.

Three verdicts:
* identical order — plain `bicategory` should close this;
* equal up to interchange — reorder with `whisker_exchange`, coherence handles rest;
* not trace-equivalent — sides differ by more than interchange.

This tactic only logs.  It never assigns the goal and never emits a proof term,
so it is sound in the kernel sense.  Its `EQUAL UP TO INTERCHANGE` verdict is
an advisory check of the lossy symbol/depth census. Its labels do not prove or
refute the original equation, even in the atomic-width regime. The separate
proof-producing replay still checks that original typed equation. -/
syntax "interchange_audit" : tactic
elab_rules : tactic
  | `(tactic| interchange_audit) => withMainContext do
    let tgt ← instantiateMVars (← (← getMainGoal).getType)
    let some (_, lhs, rhs) := (← whnfR tgt).eq?
      | throwError "interchange_audit: goal is not an equation"
    let la := layers lhs
    let ra := layers rhs
    logInfo m!"LHS layers ({la.size}): {la.toList.map toString}"
    logInfo m!"RHS layers ({ra.size}): {ra.toList.map toString}"
    if la == ra then
      logInfo m!"VERDICT: identical order — plain `bicategory` should close this."
    else if traceEq la ra then
      logInfo m!"VERDICT: EQUAL UP TO INTERCHANGE. Reorder with `whisker_exchange`; \
        coherence handles the rest."
    else
      logInfo m!"VERDICT: NOT trace-equivalent — the two sides differ by more than \
        interchange. Content atoms genuinely differ, or a hypothesis is still unused."

end CategoryTheory.Interchange
