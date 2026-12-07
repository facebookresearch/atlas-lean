/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationInfiniteProduct

/-!
The coordinates numbered `2` and `5` have distinct scalar preimages. Direct evaluation
at the same two points gives the two rows of the identity matrix. A generator with
infinite coordinate support, the constant vector `1`, still spans only constant vectors.
-/

noncomputable section

open scoped TensorProduct
open TensorEvaluationInfiniteProduct

namespace FunctionEvaluationInfiniteProductTest

local notation "S" => (⊤ : Subalgebra ℚ (ℕ → ℚ))

private def coordinateTensor (k : ℕ) : S ⊗[ℚ] ℚ :=
  (⟨fun n ↦ if n = k then 1 else 0, trivial⟩ : S) ⊗ₜ[ℚ] 1

example : (((S).tensorEvalPi ℚ (coordinateTensor 2)) 2,
    ((S).tensorEvalPi ℚ (coordinateTensor 2)) 5) = (1, 0) := by
  simp [coordinateTensor]

example : (((S).tensorEvalPi ℚ (coordinateTensor 5)) 2,
    ((S).tensorEvalPi ℚ (coordinateTensor 5)) 5) = (0, 1) := by
  simp [coordinateTensor]

example : ((Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) 2) (diagonal 2),
    (Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) 2) (diagonal 5)) = (1, 0) := by
  simp [diagonal]

example : ((Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) 5) (diagonal 2),
    (Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) 5) (diagonal 5)) = (0, 1) := by
  simp [diagonal]

example : diagonal 0 ∉ Submodule.span ℚ {(1 : ℕ → ℚ)} := by
  intro h
  obtain ⟨coefficient, hc⟩ := Submodule.mem_span_singleton.1 h
  have atZero := congrFun hc 0
  have atOne := congrFun hc 1
  simp [diagonal] at atZero atOne
  rw [atOne] at atZero
  exact zero_ne_one atZero

example (generators : Finset (ℕ → ℚ)) :
    ∃ n, diagonal n ∉ Submodule.span ℚ (↑generators : Set (ℕ → ℚ)) :=
  exists_diagonal_not_mem_span generators

example : diagonal ∉ ((S).tensorEvalPi (ℕ → ℚ)).range :=
  diagonal_not_mem_tensorEvalPi_range

end FunctionEvaluationInfiniteProductTest
