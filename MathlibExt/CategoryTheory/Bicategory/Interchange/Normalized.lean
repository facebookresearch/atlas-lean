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
# Normalized interchange — exact-endpoint replay with local coherence

`interchange_normalized` closes goals up to coherence, disjoint interchange,
and inverse cancellation, emitting kernel-checked proof. Reuses collector and
search from `Interchange.Prove` but replaces replay with exact-endpoint
variant: each generator transported once to right-associated atom words, forming
vertical chain; local swap/cancellation lifted via `assoc` and `congrArg`.
Coherence only on initial/final sides and two adjacent layers, never full chain.

## Scope
* Inverse recognition narrow: `Iso.hom` vs `inv` of defeq isos, defeq identities,
  `map₂`-lifted pairs, composite reversals. No `IsIso` instances or hypotheses.
* Bounded reduction deletes recognized inverse pairs after commuting their intervals together.
* No other generator equations; fails explicitly on different lengths, no path,
  overlapping transposition, or failed bridge.

Soundness: every step builds real proof from `swap_blocks`, `cancel_block`,
`assoc`, `congrArg`, `bicategory`; final term checked by kernel.
-/

namespace CategoryTheory.Interchange.Normalized

open Lean Meta Elab Tactic
open CategoryTheory Bicategory
open CategoryTheory.Interchange

/-- Atom word after applying one layer. -/
private def after (word : Array Expr) (it : Item) : Array Expr :=
  word.extract 0 it.pos ++ it.tgtAtoms ++ word.extract (it.pos + it.srcW) word.size

/-- One generator block transported to exact right-associated source and target. -/
private def oneBlock (C : Ctx) (word : Array Expr) (it : Item) :
    MetaM (Expr × Array Expr) := do
  let word' := after word it
  let src ← nest word C.a0
  let dst ← nest word' C.a0
  let b ← blockOf word C.a0 it
  return (← chain src #[b] dst, word')

/-- Exact-endpoint blocks for a whole layer word, built once per side. -/
private def allBlocks (C : Ctx) (items : Array Item) :
    MetaM (Array Expr × Array Expr) := do
  let mut word := C.w0
  let mut out := #[]
  for it in items do
    let (b, word') ← oneBlock C word it
    out := out.push b
    word := word'
  return (out, word)

/-- Right-associated ordinary vertical composition ending in identity. -/
private def vchain (bs : Array Expr) (stop : Expr) : MetaM Expr := do
  let mut out ← mkAppM ``CategoryStruct.id #[stop]
  for i in [0:bs.size] do
    out ← mkAppM ``CategoryStruct.comp #[bs[bs.size - 1 - i]!, out]
  return out

/-- Pin an inner chain back to the goal's outer endpoints. -/
private def pinOuter (C : Ctx) (inner : Expr) : MetaM Expr :=
  chain C.wStart #[inner] C.wStop

/-- Extract `(lhs, rhs)` from an equality proof `pf : a = b`. -/
private def sidesOf (pf : Expr) : MetaM (Expr × Expr) := do
  let some (_, a, b) := (← whnfR (← inferType pf)).eq?
    | throwError "interchange_normalized: expected equality proof"
  return (a, b)

/-- Given `pf : lhs = rhs`, apply `f` under `congrArg` at the equality's left side,
building `f lhs = f rhs` where `f` is constructed via the motive. -/
private def congrAt (pf : Expr) (f : Expr → MetaM Expr) : MetaM Expr := do
  let (a, _) ← sidesOf pf
  let aty ← inferType a
  let motive ← withLocalDeclD `x aty fun x => do
    mkLambdaFVars #[x] (← f x)
  mkCongrArg motive pf

/-- Lift a swap of adjacent blocks through right-associated chain. -/
private def liftSwapNorm (bs bs' : Array Expr) (p : Nat) (locPf : Expr) :
    MetaM Expr := do
  let some stopHom ← homApp bs[bs.size - 1]!
    | throwError "interchange_normalized: final block not a 2-cell"
  let stop := stopHom.getArg! 3
  let Q ← vchain (bs.extract (p + 2) bs.size) stop
  let a := bs[p]!
  let b := bs[p + 1]!
  let a' := bs'[p]!
  let b' := bs'[p + 1]!
  let hL ← mkAppM ``Eq.symm #[← mkAppM ``Category.assoc #[a, b, Q]]
  let hM ← congrAt locPf fun x => mkAppM ``CategoryStruct.comp #[x, Q]
  let hR ← mkAppM ``Category.assoc #[a', b', Q]
  let mut pf ← mkAppM ``Eq.trans #[hL, ← mkAppM ``Eq.trans #[hM, hR]]
  for i in [0:p] do
    let pre := bs[p - 1 - i]!
    pf ← congrAt pf fun x => mkAppM ``CategoryStruct.comp #[pre, x]
  return pf

/-- Lift a cancellation through right-associated chain. -/
private def liftCancelNorm (bs : Array Expr) (p : Nat) (locPf : Expr) :
    MetaM Expr := do
  let some stopHom ← homApp bs[bs.size - 1]!
    | throwError "interchange_normalized: final block not a 2-cell"
  let stop := stopHom.getArg! 3
  let Q ← vchain (bs.extract (p + 2) bs.size) stop
  let a := bs[p]!
  let b := bs[p + 1]!
  let hL ← mkAppM ``Eq.symm #[← mkAppM ``Category.assoc #[a, b, Q]]
  let hM ← congrAt locPf fun x => mkAppM ``CategoryStruct.comp #[x, Q]
  let hR ← mkAppM ``Category.id_comp #[Q]
  let mut pf ← mkAppM ``Eq.trans #[hL, ← mkAppM ``Eq.trans #[hM, hR]]
  for i in [0:p] do
    let pre := bs[p - 1 - i]!
    pf ← congrAt pf fun x => mkAppM ``CategoryStruct.comp #[pre, x]
  return pf

/-- Build a lambda `fun x => chain src [x] dst` for slot rewriting:
`src` and `dst` are pinned endpoints, `midTy` is the type of the middle slot. -/
private def slotLam (src dst midTy : Expr) : MetaM Expr :=
  withLocalDeclD `x midTy fun x => do
    mkLambdaFVars #[x] (← chain src #[x] dst)

private structure MoveOut where
  items : Array Item
  blocks : Array Expr
  pf : Expr

/-- Certify one step with local coherence only. -/
private def oneMove (C : Ctx) (items : Array Item) (bs : Array Expr)
    (st : Step) : TacticM MoveOut := do
  let p := match st with | .swap i => i | .cancel i _ => i
  let x := items[p]!
  let y := items[p + 1]!
  let (words, _) ← simulate C.w0 items
  let word := words[p]!
  let pairWord := after (after word x) y
  let objs ← objsOf word C.a0
  let (rwPf, items', bs') ← match st with
    | .swap _ => do
        let some (fst, snd) := swapAdj x y
          | throwError "interchange_normalized: overlapping layers cannot swap"
        let (lft, rgt, flipped) :=
          if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
        let iA := lft.pos
        let iM := lft.pos + lft.srcW
        let iR := rgt.pos
        let A ← nest (word.extract 0 iA) objs[iA]!
        let M ← nest (word.extract iM iR) objs[iM]!
        let Z ← nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
        let base ← mkAppM ``swap_blocks #[A, lft.gen, M, rgt.gen, Z]
        let pf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
        let (b₁, w₁) ← oneBlock C word fst
        let (b₂, w₂) ← oneBlock C w₁ snd
        unless w₂ == pairWord do
          throwError "interchange_normalized: swap changed post-pair word"
        pure (pf, (items.set! p fst).set! (p+1) snd,
          (bs.set! p b₁).set! (p+1) b₂)
    | .cancel _ wit => do
        unless pairWord == word do
          throwError "interchange_normalized: cancellation changed word"
        let A ← nest (word.extract 0 x.pos) objs[x.pos]!
        let Z ← nest (word.extract (x.pos + x.srcW) word.size) objs[x.pos + x.srcW]!
        pure (← mkAppM ``cancel_block #[A, x.gen, y.gen, wit, Z],
          items.extract 0 p ++ items.extract (p+2) items.size,
          bs.extract 0 p ++ bs.extract (p+2) bs.size)
  let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
    | throwError "interchange_normalized: slot not equality"
  let src ← nest word C.a0
  let dst ← nest pairWord C.a0
  let slot ← slotLam src dst (← inferType mid)
  let wrapped ← mkCongrArg slot rwPf
  let before ← mkAppM ``CategoryStruct.comp #[bs[p]!, bs[p+1]!]
  let after ← match st with
    | .swap _ => mkAppM ``CategoryStruct.comp #[bs'[p]!, bs'[p+1]!]
    | .cancel _ _ => mkAppM ``CategoryStruct.id #[src]
  let hB ← byBicategory (← mkEq before (slot.beta #[mid]))
  let hA ← byBicategory (← mkEq (slot.beta #[mid']) after)
  let locPf ← mkAppM ``Eq.trans #[hB, ← mkAppM ``Eq.trans #[wrapped, hA]]
  let inner ← match st with
    | .swap _ => liftSwapNorm bs bs' p locPf
    | .cancel _ _ => liftCancelNorm bs p locPf
  let (innerL, _) ← sidesOf inner
  let innerTy ← inferType innerL
  let outSlot ← withLocalDeclD `x innerTy fun q => do
    mkLambdaFVars #[q] (← pinOuter C q)
  return ⟨items', bs', ← mkCongrArg outSlot inner⟩

private structure ReplayOut where
  cur : Expr
  pf : Expr

private def replayNorm (C : Ctx) (start : Expr) (items0 : Array Item)
    (steps : Array Step) : TacticM ReplayOut := do
  let (bs0, final0) ← allBlocks C items0
  let inner0 ← vchain bs0 (← nest final0 C.a0)
  let out0 ← pinOuter C inner0
  let init ← byBicategory (← mkEq start out0)
  let mut cur := out0
  let mut pf := init
  let mut items := items0
  let mut bs := bs0
  for st in steps do
    let r ← oneMove C items bs st
    let (old, new) ← sidesOf r.pf
    unless ← isDefEq old cur do
      throwError "interchange_normalized: step boundary mismatch"
    pf ← mkAppM ``Eq.trans #[pf, r.pf]
    cur := new
    items := r.items
    bs := r.blocks
  return ⟨cur, pf⟩

/-- `interchange_normalized` — normalized exact-endpoint replay.

Closes goals up to coherence, disjoint interchange, and inverse cancellation.
Search and reduction reuse `Interchange.Prove`; replay keeps coherence local
to each move. Fails rather than guessing when inverse pair is separated by
non-commuting layer, invertibility is not recognized, generator equation is
needed, or intervals overlap. -/
elab "interchange_normalized" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange_normalized: goal not equation"
  let some hty ← homApp lhs
    | throwError "interchange_normalized: goal not 2-cell equation"
  let a0 := (← homObjs (hty.getArg! 2)).1
  let C : Ctx := ⟨flatten1 (hty.getArg! 2), a0, hty.getArg! 2, hty.getArg! 3⟩
  let la ← collect lhs #[] #[]
  let ra ← collect rhs #[] #[]
  let (la', stepsL) ← reduceWord la #[] la.size
  let (ra', stepsR) ← reduceWord ra #[] ra.size
  if la'.size != ra'.size then
    throwError "interchange_normalized: reduced sides differ in length \
      ({la'.size} vs {ra'.size})"
  let tr ← match ← search ra' true 4000 la' 0 #[] with
    | some t => pure t
    | none => match ← search ra' false 4000 la' 0 #[] with
      | some t => pure t
      | none => throwError "interchange_normalized: no interchange path"
  let L ← replayNorm C lhs la (stepsL ++ tr)
  let R ← replayNorm C rhs ra stepsR
  let bridge ← byBicategory (← mkEq L.cur R.cur)
  let final ← mkAppM ``Eq.trans #[L.pf,
    ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.symm #[R.pf]]]
  unless ← isDefEq (← inferType final) tgt do
    throwError "interchange_normalized: wrong type"
  logInfo m!"interchange_normalized: replayed {(stepsL ++ tr).size}+{stepsR.size} move(s)"
  goal.assign final

end CategoryTheory.Interchange.Normalized

end
