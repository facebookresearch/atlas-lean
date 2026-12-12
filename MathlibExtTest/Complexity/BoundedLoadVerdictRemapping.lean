/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BoundedLoadVerdictRemapping
public meta import MathlibExt.Complexity.BoundedLoadVerdictRemapping

open MapLoad
private def a (x : Fin 3) := decide (x≠0)
example : IsLeast {e | ∃ f : Fin 3 → Fin 3,Cap f 1 ∧ mistakes a (fun _ => false) f=e} 2 :=
  (optimum a (fun _ : Fin 3 => false) 1 (by decide)).1
example : ¬ ∃ f : Fin 3 → Bool, Cap f 1 ∧ ∀ x,a x=f x := by
  intro h; have bad := (exactMap a (id : Bool → Bool) 1).1 h true
  exact (by decide : ¬(Finset.univ.filter (fun x => a x=true)).card≤
    (Finset.univ.filter (fun y : Bool => y=true)).card*1) bad
