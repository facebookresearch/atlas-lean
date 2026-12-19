/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Pi
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation

/-!
# Evaluation with finite products of coefficient algebras

For a subalgebra of scalar-valued functions, simultaneous tensor evaluation with values in
a finite product of coefficient algebras is componentwise under the native tensor product
comparison. Each component can independently prescribe any function in the range of its own
tensor evaluation; the inverse tensor product comparison assembles their witnesses.
-/

public section

open scoped TensorProduct

namespace Subalgebra

variable {R X ι : Type*} [CommSemiring R] (S : Subalgebra R (X → R))
  (B : ι → Type*) [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]

/-- The `i`th component of simultaneous evaluation with product coefficients is the
simultaneous evaluation of the `i`th tensor component of the native finite-product comparison. -/
theorem tensorEvalPi_piRight_apply [Fintype ι] [DecidableEq ι]
    (z : S ⊗[R] (∀ i, B i)) (x : X) (i : ι) :
    S.tensorEvalPi (∀ j, B j) z x i =
      S.tensorEvalPi (B i) (Algebra.TensorProduct.piRight R R S B z i) x := by
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    simp only [tensorEvalPi_apply, tensorEval_tmul, Algebra.TensorProduct.piRight_tmul,
      Pi.smul_apply]
  | add z w hz hw =>
    simp only [map_add, Pi.add_apply, hz, hw]

/-- A function into a finite product of coefficient algebras is in the range of simultaneous
tensor evaluation precisely when each component function is in the corresponding range.
This imposes no freeness or projectivity assumption on the coefficients. -/
theorem mem_range_tensorEvalPi_pi_iff [Finite ι] (f : X → ∀ i, B i) :
    f ∈ Set.range (S.tensorEvalPi (∀ i, B i)) ↔
      ∀ i, (fun x ↦ f x i) ∈ Set.range (S.tensorEvalPi (B i)) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨Algebra.TensorProduct.piRight R R S B z i,
      funext fun x ↦ (S.tensorEvalPi_piRight_apply B z x i).symm⟩
  · intro hf
    choose t ht using hf
    let e := Algebra.TensorProduct.piRight R R S B
    refine ⟨e.symm t, ?_⟩
    funext x i
    rw [S.tensorEvalPi_piRight_apply B, show e (e.symm t) = t from e.apply_symm_apply t]
    exact congrFun (ht i) x

end Subalgebra
