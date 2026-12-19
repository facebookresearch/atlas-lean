/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NestedQBF
meta import CSLibExt.Complexity.NestedQBF
meta import CSLibExt.Complexity.KeyTheorems.TQBFDefs

/-! # Dependency, polarity and disjoint sibling scopes in the actual emitted three-CNF -/
open Cslib.Complexity.NestedQBF
open Cslib.Logic.LegacyPL
private def check (cs : CNF) : List (Bool × Nat) → (Nat → Bool) → Bool
  | [],a => cs.all (fun c => c.any (fun l => a l.1 == l.2))
  | (ex,i)::rest,a => let t := check cs rest (Function.update a i true)
                      let f := check cs rest (Function.update a i false)
                      if ex then t || f else t && f
private def verdict (f : Formula 0) := let (p,cs) := compile f; check cs p (fun _ => false)
private def x : Formula 2 := .atom 1
private def y : Formula 2 := .atom 0
private def equalBits : Formula 2 := .bin false (.bin true x y) (.bin true (.neg x) (.neg y))
private def canRespond : Formula 0 := .bind false (.bind true equalBits)
private def fixedGuess : Formula 0 := .bind true (.bind false equalBits)
#guard verdict canRespond
#guard !(verdict fixedGuess)
#guard !(verdict (.neg canRespond))
#guard verdict (.neg fixedGuess)
private def siblings : Formula 0 := .bin false (.bind false (.atom 0)) (.bind true (.neg (.atom 0)))
#guard verdict siblings
#guard !(verdict (.neg siblings))
#guard ((compile siblings).1.take 2) == [(false,0),(true,1)]
#guard ((compile (.neg siblings)).1.take 2) == [(true,0),(false,1)]
#guard ((compile canRespond).1.drop 2).all Prod.fst
#guard ((compile canRespond).2.all fun c => c.length ≤ 3)
#guard (compile canRespond).1.map Prod.snd == List.range (compile canRespond).1.length
#guard !(verdict (.const false)) && verdict (.const true)
#guard charge canRespond ≤ 202*(nodes canRespond+1)^2
