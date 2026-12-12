/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation

/-!
# Evaluation with trivial square-zero coefficients

A tensor with coefficients in the trivial square-zero extension of `R` by `M` splits linearly
into a scalar function and a tensor with coefficients in `M`. Simultaneous evaluation takes
the body from the scalar function and the infinitesimal part from the natural tensor-to-function
map on the module tensor. In particular the two image conditions are independent.
-/

public section

open scoped TensorProduct

namespace Subalgebra

variable {R X : Type*} [CommRing R] (S : Subalgebra R (X → R))
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The underlying linear splitting of a tensor with trivial square-zero coefficients.
The right tensor factor has underlying module `R × M`, and the scalar tensor factor is
identified with `S` by the right unitor. -/
def trivSqZeroTensorSplit : S ⊗[R] TrivSqZeroExt R M ≃ₗ[R] S × (S ⊗[R] M) :=
  let e : TrivSqZeroExt R M ≃ₗ[R] R × M := LinearEquiv.refl R (R × M)
  (e.lTensor S).trans ((TensorProduct.prodRight R R S R M).trans
    ((TensorProduct.rid R S).prodCongr (LinearEquiv.refl R (S ⊗[R] M))))

/-- A pure tensor contributes the scalar coefficient to the body and the module coefficient
to the right factor of the split tensor. -/
theorem trivSqZeroTensorSplit_tmul (f : S) (w : TrivSqZeroExt R M) :
    S.trivSqZeroTensorSplit M (f ⊗ₜ[R] w) = (w.fst • f, f ⊗ₜ[R] w.snd) := by
  simp only [trivSqZeroTensorSplit, LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    LinearEquiv.prodCongr_apply]
  rfl

variable [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

local notation "directionEval" => LinearMap.comp (TensorProduct.piScalarRightHom R R M X)
  (LinearMap.comp (LinearMap.lTensor M (AlgHom.toLinearMap (Subalgebra.val S)))
    (LinearEquiv.toLinearMap (TensorProduct.comm R S M)))

/-- The actual simultaneous evaluation reads the body as a scalar function and the infinitesimal
part by the native tensor-to-function comparison on the module factor. -/
theorem tensorEvalPi_trivSqZero (z : S ⊗[R] TrivSqZeroExt R M) (x : X) :
    S.tensorEvalPi (TrivSqZeroExt R M) z x =
      ((S.trivSqZeroTensorSplit M z).1.val x,
        directionEval (S.trivSqZeroTensorSplit M z).2 x) := by
  induction z using TensorProduct.inductionOn with
  | tmul f w =>
    rw [tensorEvalPi_apply, tensorEval_tmul, trivSqZeroTensorSplit_tmul]
    apply TrivSqZeroExt.ext
    · change f.val x * w.fst = w.fst * f.val x
      exact mul_comm _ _
    · simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.piScalarRightHom_tmul]
      rfl
  | add z w hz hw =>
    simp only [map_add, Pi.add_apply, hz, hw, Prod.fst_add, Prod.snd_add, Subalgebra.coe_add]
    rfl

/-- A function with trivial square-zero values is attained by simultaneous tensor evaluation
exactly when its body lies in the scalar subalgebra and its infinitesimal part lies in the image
of the natural module tensor comparison from that subalgebra. Neither condition restricts the
choice of a witness for the other. -/
theorem mem_range_tensorEvalPi_trivSqZero_iff (g : X → TrivSqZeroExt R M) :
    g ∈ Set.range (S.tensorEvalPi (TrivSqZeroExt R M)) ↔
      (fun x ↦ (g x).fst) ∈ S ∧ (fun x ↦ (g x).snd) ∈ Set.range directionEval := by
  constructor
  · rintro ⟨z, rfl⟩
    have hb : (fun x ↦ (S.tensorEvalPi (TrivSqZeroExt R M) z x).fst) =
        (S.trivSqZeroTensorSplit M z).1.val :=
      funext fun x ↦ congrArg TrivSqZeroExt.fst (S.tensorEvalPi_trivSqZero M z x)
    refine ⟨?_, (S.trivSqZeroTensorSplit M z).2, ?_⟩
    · rw [hb]
      exact (S.trivSqZeroTensorSplit M z).1.property
    · exact funext fun x ↦ (congrArg TrivSqZeroExt.snd (S.tensorEvalPi_trivSqZero M z x)).symm
  · rintro ⟨hb, t, ht⟩
    let f : S := ⟨_, hb⟩
    let e := S.trivSqZeroTensorSplit M
    refine ⟨e.symm (f, t), funext fun x ↦ ?_⟩
    rw [S.tensorEvalPi_trivSqZero M, show e (e.symm (f, t)) = (f, t) from e.apply_symm_apply _]
    exact TrivSqZeroExt.ext rfl (congrFun ht x)

end Subalgebra
