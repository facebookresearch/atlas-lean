/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.IterationFrom

/-! Tests for `MathlibExt.Computability.TuringMachine.IterationFrom`: the iteration of a
polynomial-time map started from a computed initial value, for an orbit bounded by a polynomial
instead of by a constant growth per step. -/

namespace MetaMathlibExt

open Turing TM2Iteration ComplexityTheory

/-- Starting from the identity and iterating the identity keeps the input, with the identity
polynomial as orbit bound. -/
example {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun b : β => id^[(BitstringEncoding.bitEncode (id b)).length + 1] (id b)) :=
  IsPolyTime.iterate_from (init := id) ⟨idComputableInPolyTime _⟩ ⟨idComputableInPolyTime _⟩
    Polynomial.X (fun _ _ _ => by simp)

/-- Any larger polynomial is an admissible orbit bound. -/
example {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun b : β => id^[(BitstringEncoding.bitEncode (id b)).length + 1] (id b)) :=
  IsPolyTime.iterate_from (init := id) ⟨idComputableInPolyTime _⟩ ⟨idComputableInPolyTime _⟩
    (Polynomial.X ^ 2 + 5) (fun _ _ _ => by
      simp only [Function.iterate_id, id_eq, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      exact le_trans (Nat.le_self_pow two_ne_zero _) (Nat.le_add_right _ _))

/-- The number of iterations is one more than the length of the encoded initial value. -/
example {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {init : α → β}
    (hinit : IsPolyTime init) {f : β → β} (hf : IsPolyTime f) (P : Polynomial ℕ)
    (hP : ∀ a, ∀ i ≤ (BitstringEncoding.bitEncode (init a)).length + 1,
      (BitstringEncoding.bitEncode (f^[i] (init a))).length ≤
        P.eval (BitstringEncoding.bitEncode (init a)).length) :
    IsPolyTime (fun a => f^[(BitstringEncoding.bitEncode (init a)).length + 1] (init a)) :=
  hinit.iterate_from hf P hP

end MetaMathlibExt
