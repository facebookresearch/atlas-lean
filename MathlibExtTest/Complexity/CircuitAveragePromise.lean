/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Complexity.CircuitAveragePromise
import Mathlib.Tactic

/-! # Hardwiring a shared circuit and checking the strict CA boundary -/

namespace MathlibExt.Complexity.CircuitAveragePromiseTest
open CircuitAveragePromise Finset
-- If data is false, the output is AND of two fair coins; if true, it is OR of them.
private def C : Circuit (Unit ⊕ Fin 2) := .bus 1 (fun _ ↦ .conj (.var (.inr 0)) (.var (.inr 1)))
  (.disj (.var (.inl 0)) (.conj (.var (.inr (.inl ())))
    (.disj (.var (.inr (.inr 0))) (.var (.inr (.inr 1))))))
private theorem means (b : Bool) : mu (C.fixInput (fun _ ↦ b)) = if b then 3/4 else 1/4 := by
  unfold mu mean; rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
  cases b <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,finTwoArrowEquiv_symm_apply,
    Circuit.fix_spec, C, Circuit.eval, bit] <;> norm_cast
-- At p=1/4 the low case is promised no; equality at p+1/2 is not promised yes.
example : mu (C.fixInput (fun _ ↦ false)) ≤ 1/4 ∧ ¬1/4 + 1/2 < mu (C.fixInput (fun _ ↦ true)) ∧
    1/4 + 1/3 < mu (C.fixInput (fun _ ↦ true)) := by norm_num [means]
-- The counter's tie rule on two independent evaluations differs from rounding a tie up.
example (r : Fin 2 × Unit → Bool) :
    ((Circuit.var ()).amplify 2).eval r = (r (0,()) && r (1,())) := by
  rw [(Circuit.amplify_spec _ _).1]; simp only [Fin.sum_univ_two,Circuit.eval]
  cases r (0,()) <;> cases r (1,()) <;> decide
end MathlibExt.Complexity.CircuitAveragePromiseTest
