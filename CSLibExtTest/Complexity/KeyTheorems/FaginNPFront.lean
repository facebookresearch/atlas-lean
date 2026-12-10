/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Front

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP.FrontTests

open MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP MetaMathlibExt.TM2Program

-- One vertex without edges: the certificate `[true, false]` has unary prefix `1`, the input
-- encodes the number `1` (payload `[true]`) and the edge table `[false]` (block `[true, false,
-- false]`).
example : frontOut [true, true, false, true, false, false] [true, false] =
    some (1, [false], []) := by decide

-- The empty graph: unary prefix `0`, payload empty, no edge blocks; the rest of the certificate
-- is kept.
example : frontOut [false] [false, true, true] = some (0, [], [true, true]) := by decide

-- Failed checks: no zero in the certificate, a first block decoding to another number, an edge
-- table of the wrong length, and a malformed edge block.
example : frontOut [false] [true, true] = none := by decide
example : frontOut [false] [true, false] = none := by decide
example : frontOut [true, true, false] [true, false] = none := by decide
example : frontOut [true, true, false, true, false, true] [true, false] = none := by decide

-- Evaluator stacks and front-end stacks.
example : IsEvalStack (K.Z : K 1) := trivial
example : IsEvalStack (K.V 0 : K 1) := trivial
example : ¬ IsEvalStack (K.N : K 1) := id
example : ¬ IsEvalStack (K.T : K 1) := id

example : Fintype.card FrL = 30 := by decide

/-- The front end as a complete machine: its own labels, and three halting exit labels. -/
private def frontM : FrL ⊕ Fin 3 → Stmt 1 (FrL ⊕ Fin 3)
  | .inl l => frontProg Sum.inl (.inr 0) (.inr 1) (.inr 2) l
  | .inr _ => .halt

-- `front_run` applies to it, with the program hypothesis discharged by `rfl`.
example : ∃ (v' : Bool) (S' : Stk 1),
    RunLe frontM (frontPoly.eval 8)
      ⟨some (.inl .start), false,
        Function.update (Function.update (fun _ => []) .X [true, true, false, true, false, false])
          .W [true, false]⟩
      ⟨some (.inr 0), v', S'⟩ ∧
    S' .N = cnt true 1 ∧ S' .T = [false] ∧ S' .W = [] ∧ ∀ k, IsEvalStack k → S' k = [] := by
  have h := front_run (M := frontM) (ι := Sum.inl) (go := .inr 0) (zero := .inr 1)
    (no := .inr 2) (fun _ => rfl) [true, true, false, true, false, false] [true, false] false
  have hf : frontOut [true, true, false, true, false, false] [true, false] =
      some (1, [false], []) := by decide
  rw [hf] at h
  simpa using h

-- A rejected input reaches the exit label `no`.
example : ∃ (v' : Bool) (S' : Stk 1),
    RunLe frontM (frontPoly.eval 5)
      ⟨some (.inl .start), false,
        Function.update (Function.update (fun _ => []) .X [true, true, false]) .W [true, false]⟩
      ⟨some (.inr 2), v', S'⟩ := by
  have h := front_run (M := frontM) (ι := Sum.inl) (go := .inr 0) (zero := .inr 1)
    (no := .inr 2) (fun _ => rfl) [true, true, false] [true, false] false
  have hf : frontOut [true, true, false] [true, false] = none := by decide
  rw [hf] at h
  simpa using h

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP.FrontTests
