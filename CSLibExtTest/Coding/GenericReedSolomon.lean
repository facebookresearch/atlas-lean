/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.GenericReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial

variable {F : Type*} [Field F] {n k : ℕ}

example {w : Fin n → EvaluationField F n} : w ∈ genericCode F n k ↔
    ∃ f : Polynomial (EvaluationField F n), f.degree < k ∧
      (fun i => f.eval (symbolicPoint F n i)) = w := mem_code

example : Function.Injective (symbolicPoint F n) := (algebraicIndependent_symbolicPoint F n).injective

example [Fintype F] [Nonempty (Fin n ↪ F)] : randomPuncturing F n k =
    (PMF.uniformFintype (Fin n ↪ F)).map (fun e : Fin n ↪ F => code e k) := rfl

example (P : LinearCode F (Fin n) → Prop) (h : ∀ a : Fin n → F, P (code a k)) :
    HoldsGenerically F n k P := ⟨1, ⟨0, by simp⟩, fun a _ => h a⟩

-- Over F₂ the two rational values of X both satisfy X²=X, but the symbolic variable does not.
example (x : ZMod 2) : x ^ 2 - x = 0 := by fin_cases x <;> decide

example (i : Fin n) : (symbolicPoint (ZMod 2) n i) ^ 2 - symbolicPoint (ZMod 2) n i ≠ 0 := by
  intro h
  have ht := (algebraicIndependent_symbolicPoint (ZMod 2) n).transcendental i
  apply X_pow_sub_X_ne_zero (R := ZMod 2) (n := 2) (by decide)
  apply (transcendental_iff.mp ht)
  simpa using h

end Cslib.CodingTheory.ReedSolomon
