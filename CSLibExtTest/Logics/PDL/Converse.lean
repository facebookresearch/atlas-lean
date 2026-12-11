/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.Converse

/-!
# Tests for converse propositional dynamic logic

A three-world chain has forward arrows from `0` to `1` and `1` to `2`, and the sole
propositional atom holds at `1`. The tests distinguish forward and backward literals and
exercise sequencing, tests, choice, iteration, boxes, and satisfiability.
-/

set_option autoImplicit false

namespace CSLibExtTest.Logics.PDL.Converse

open Cslib.PDL.Converse

private def chain : Cslib.PDL.Model (Fin 3) Unit Unit where
  rel := fun _ x y => y.val = x.val + 1
  valuation := fun x _ => x = 1

example : ProgRel chain (Program.forward ()) 0 1 := rfl

example : ProgRel chain (Program.backward ()) 1 0 := rfl

example : ¬ ProgRel chain (Program.backward ()) 0 1 := by
  change ¬ (0 : ℕ) = 2
  decide

example : ¬ ProgRel chain (Program.forward ()) 1 0 := by
  change ¬ (0 : ℕ) = 2
  decide

example : ProgRel chain (.seq (Program.backward ()) (.test (.atom ()))) 2 1 :=
  ⟨1, rfl, rfl, rfl⟩

example : ProgRel chain (.choice (Program.forward ()) (Program.backward ())) 1 0 :=
  Or.inr rfl

example : ProgRel chain (.star (Program.backward ())) 2 0 :=
  Relation.ReflTransGen.head (b := (1 : Fin 3)) rfl (Relation.ReflTransGen.single rfl)

example : ProgRel chain (.star (Program.backward ())) 0 0 := Relation.ReflTransGen.refl

example : Sat chain (.box (Program.backward ()) (.atom ())) 2 := by
  intro x hx
  change 2 = x.val + 1 at hx
  exact Fin.ext (Nat.succ.inj hx.symm)

example : ¬ Sat chain (.box (Program.backward ()) (.atom ())) 1 := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h 0 rfl)

example : Satisfiable.{0, 0, 0} (Cslib.PDL.Formula.dia (Program.backward ()) (.atom ())) :=
  ⟨Fin 3, chain, 2, fun h => h 1 rfl rfl⟩

end CSLibExtTest.Logics.PDL.Converse
