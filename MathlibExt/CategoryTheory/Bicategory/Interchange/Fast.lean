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

public import MathlibExt.CategoryTheory.Bicategory.Interchange.Prove

public meta section


/-!
# Fast interchange `interchange'` — strict-first scheduling

`interchange'` uses the same proof-producing procedure as `interchange`
(`Interchange/Prove.lean`): collection with true strand-interval trace
via `Item`/`collect`, bounded recognized inverse-pair reduction via
`reduceWord`, bounded backtracking search for a disjoint-interval
commutation sequence, and kernel-checked replay via `swap_blocks`,
`cancel_block`, and coherence bridges `byBicategory`.

Only scheduling differs from `interchange`: `interchange'` tries strict
search first (requiring matching strand positions after bubbling) and
falls back to non-strict search (generator-only matching) only when
strict search fails. When duplicate generators are present — syntactically
equal copies at distinct strand positions — non-strict search cannot
distinguish the copies and explores factorial permutations. Strict
matching distinguishes them by interval, so when it succeeds the second
search is pure waste. This scheduling avoids factorial behavior on such
goals while retaining the bounded non-strict fallback when strict search
finds no candidate. No geodesic or completeness theorem is asserted.

Soundness is unchanged: every step is a real proof built by `replay`, and
the assembled term is `isDefEq`-checked against the goal before assignment
and re-checked by the kernel afterwards.
-/

namespace CategoryTheory.Interchange

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

/-- `interchange`, with the non-strict permutation search used only as a fallback.

Uses the same proof-producing procedure as `interchange`; only the search
scheduling differs: strict search first, non-strict only on strict failure.
This avoids factorial blowup when duplicate generators are present. -/
elab "interchange'" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange': goal is not an equation of 2-cells"
  let some hty ← homApp lhs
    | throwError "interchange': goal is not an equation of 2-cells"
  let C : Ctx := { w0 := flatten1 (hty.getArg! 2), a0 := (← homObjs (hty.getArg! 2)).1,
                   wStart := hty.getArg! 2, wStop := hty.getArg! 3 }
  let la ← collect lhs #[] #[]
  let ra ← collect rhs #[] #[]
  let (la', stepsL) ← reduceWord la #[] la.size
  let (ra', stepsR) ← reduceWord ra #[] ra.size
  if la'.size != ra'.size then
    throwError "interchange': the two sides have different numbers of generators \
      ({la'.size} vs {ra'.size})"
  let fuel := 4000
  let mut cands : Array (Array Step) := #[]
  if let some t ← search ra' true fuel la' 0 #[] then
    cands := cands.push t
  else if let some t ← search ra' false fuel la' 0 #[] then
    cands := cands.push t
  if cands.isEmpty then
    throwError "interchange': the two sides are not equal up to interchange (no sequence of \
      disjoint adjacent transpositions relates the two generator orders)"
  let mut final? : Option Expr := none
  let mut err? : Option Exception := none
  for tr in cands do
    if final?.isNone then
      let saved ← saveState
      try
        let (curL, pfL, _) ← replay C lhs la (stepsL ++ tr)
        let (curR, pfR, _) ← replay C rhs ra stepsR
        let bridge ← byBicategory (← mkEq curL curR)
        final? ← some <$>
          mkAppM ``Eq.trans #[pfL, ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.symm #[pfR]]]
      catch ex =>
        saved.restore
        err? := some ex
  let some final := final? | throw err?.get!
  unless ← isDefEq (← inferType final) tgt do
    throwError "interchange': internal error, constructed proof has the wrong type"
  goal.assign final

end CategoryTheory.Interchange

end
