/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation

/-!
# The image of tensor evaluation for a finite coefficient basis

A function into the coefficient algebra lies in the range of simultaneous tensor evaluation
if and only if each of its scalar coordinate functions belongs to the given function
subalgebra. A finite coefficient basis gives a single finite reconstruction sum valid
at all points, without a finiteness hypothesis on the point type.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X B ι : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (S : Subalgebra R (X → R)) (basis : Module.Basis ι R B)

private theorem eval_reconstruction [Fintype ι] (f : X → B)
    (hf : ∀ i, (fun x ↦ basis.repr (f x) i) ∈ S) :
    S.tensorEvalPi B (∑ i, (⟨fun x ↦ basis.repr (f x) i, hf i⟩ : S) ⊗ₜ[R] basis i) = f := by
  funext x
  rw [tensorEvalPi_apply, map_sum]
  simpa only [tensorEval_tmul] using basis.sum_repr (f x)

/-- With a finite coefficient basis, a function is in the range of simultaneous evaluation
exactly when each of its scalar coordinate functions belongs to `S`. -/
theorem mem_tensorEvalPi_range_iff [Finite ι] (f : X → B) :
    f ∈ (S.tensorEvalPi B).range ↔ ∀ i, (fun x ↦ basis.repr (f x) i) ∈ S := by
  constructor
  · rintro ⟨z, rfl⟩ i
    convert ((basis.baseChange S).repr z i).property using 1
    funext x
    exact (S.baseChange_repr_apply_eval basis z x i).symm
  · intro hf
    let _ := Fintype.ofFinite ι
    exact ⟨_, eval_reconstruction S basis f hf⟩

/-- Simultaneous evaluation identifies the tensor algebra with its algebraic range when
the coefficient algebra has a basis. -/
def tensorEvalPiRangeEquiv : S ⊗[R] B ≃ₐ[R] (S.tensorEvalPi B).range :=
  AlgEquiv.ofInjective (S.tensorEvalPi B) (S.tensorEvalPi_injective basis)

/-- The forward map of the range equivalence is simultaneous evaluation. -/
@[simp] theorem tensorEvalPiRangeEquiv_apply (z : S ⊗[R] B) :
    (S.tensorEvalPiRangeEquiv basis z).val = S.tensorEvalPi B z := rfl

/-- For a finite coefficient basis the inverse sends a range element to the sum of its
scalar coordinate functions tensored with their respective basis elements. -/
theorem tensorEvalPiRangeEquiv_symm_apply [Fintype ι] (f : (S.tensorEvalPi B).range) :
    (S.tensorEvalPiRangeEquiv basis).symm f =
      ∑ i, (⟨fun x ↦ basis.repr (f.val x) i,
        (S.mem_tensorEvalPi_range_iff basis f.val).mp f.property i⟩ : S) ⊗ₜ[R] basis i := by
  apply (S.tensorEvalPiRangeEquiv basis).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (eval_reconstruction S basis f.val _).symm

end Subalgebra
