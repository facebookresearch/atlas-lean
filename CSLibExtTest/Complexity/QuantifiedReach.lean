/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.QuantifiedReach
meta import CSLibExt.Complexity.QuantifiedReach

/-! # Evaluate the generated syntax independently on an asymmetric two-step instance -/

open Cslib.Logic.PL Cslib.Complexity.QuantifiedReach

private def propEval {V} (r : V → Bool) : Proposition V → Bool
  | .atom a => r a
  | .falsum => false
  | .and a b => propEval r a && propEval r b
  | .or a b => propEval r a || propEval r b
  | .imp a b => !(propEval r a) || propEval r b

private def check {V} [DecidableEq V] : Formula V → (V → Bool) → Bool
  | .leaf p,r => propEval r p
  | .guard p f,r => !(propEval r p) || check f r
  | .bind ex v f,r => let l := check f (Function.update r v false)
                      let h := check f (Function.update r v true)
                      if ex then l || h else l && h

-- The next word has bit 0 set and copies the old bit 0 into bit 1.
private def shift : Proposition (Bool × Fin 2) := .and (.atom (true,0))
  (.and (.imp (.atom (true,1)) (.atom (false,0))) (.imp (.atom (false,0)) (.atom (true,1))))

#guard !(check (compile shift 0) (fun (k,_) => k == 1))
#guard check (compile shift 1) (fun (k,_) => k == 1)
#guard !(check (compile shift 2) (fun (k,_) => k == 0))
#guard check (compile shift 0) (fun _ => false)
#guard treeSize (compile shift 2) == 201
#guard check (instanceFor shift (fun _ => false) (fun _ => true)) (fun _ => true)
#guard !(check (instanceFor shift (fun _ => true) (fun _ => false)) (fun _ => false))
