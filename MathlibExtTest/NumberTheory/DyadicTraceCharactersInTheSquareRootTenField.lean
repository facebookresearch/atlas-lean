/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicTraceCharactersInTheSquareRootTenField

open MetaMathlibExt

example (a b : ℚ) :
    Algebra.trace ℚ (QuadraticAlgebra ℚ 10 0) (⟨a, b⟩ * ⟨0, 1 / (10 * 2 ^ (3 + 1))⟩) =
      b / 2 ^ 3 :=
  (square_root_ten_dyadic_trace_parameters 3 a b).1

example : ∃ e, Function.Bijective
    (fun z : Fin 8 × Fin 4 ↦ Ideal.Quotient.mk
      (Ideal.span ({(2 : Zsqrtd 10), ⟨0, 1⟩} : Set (Zsqrtd 10)) ^ 5)
      (⟨z.1.val, z.2.val⟩ : Zsqrtd 10)) ∧
      Function.Injective (e : Fin 8 × Fin 4 ≃ (((Zsqrtd 10) ⧸
        Ideal.span ({(2 : Zsqrtd 10), ⟨0, 1⟩} : Set (Zsqrtd 10)) ^ 5) →+
        AddCircle (1 : ℚ))) := by
  obtain ⟨e, h, _⟩ := square_root_ten_dyadic_trace_characters 2 true (by decide)
  exact ⟨e, h, e.injective⟩
