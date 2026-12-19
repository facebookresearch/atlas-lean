/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation

/-!
# Ideal-valued tensor evaluation

Suppose simultaneous evaluation with coefficients in `B ⧸ I` separates tensors. Then a tensor
with coefficients in `B` evaluates everywhere into `I` exactly when the tensor itself comes
from one with coefficients in the `R`-module `I`. Right exactness gives this result for any
scalar function subalgebra, without a flatness hypothesis.
-/

public section

open scoped TensorProduct

namespace Subalgebra

variable {R X B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  (S : Subalgebra R (X → R)) (I : Ideal B)

local notation "J" => Submodule.restrictScalars R I
local notation "idealEval" => LinearMap.comp (TensorProduct.piScalarRightHom R R J X)
  (LinearMap.comp (LinearMap.lTensor J (AlgHom.toLinearMap (Subalgebra.val S)))
    (LinearEquiv.toLinearMap (TensorProduct.comm R S J)))

/-- Evaluating a tensor after the ideal inclusion gives the underlying value of the native
module tensor-to-function comparison. -/
theorem tensorEvalPi_lTensor_idealSubtype (t : S ⊗[R] J) (x : X) :
    S.tensorEvalPi B ((Submodule.subtype J).lTensor S t) x = (idealEval t x : B) := by
  induction t using TensorProduct.inductionOn with
  | tmul s a =>
    rw [tensorEvalPi_apply, LinearMap.lTensor_tmul, tensorEval_tmul]
    change s.val x • (a : B) = ↑(TensorProduct.piScalarRightHom R R J X
      (S.val.toLinearMap.lTensor J (TensorProduct.comm R S J (s ⊗ₜ[R] a))) x)
    rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.piScalarRightHom_tmul]
    rfl
  | add s t hs ht =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, hs, ht]

/-- If simultaneous evaluation with quotient coefficients is injective, every tensor whose
values lie in the ideal lifts along the scalar extension of the ideal inclusion. The lift
is of the given tensor, not just of its evaluated function. -/
theorem exists_idealTensor_of_tensorEvalPi_mem
    (hinj : Function.Injective (S.tensorEvalPi (B ⧸ I)))
    (z : S ⊗[R] B) (hz : ∀ x, S.tensorEvalPi B z x ∈ I) :
    ∃ t : S ⊗[R] J, (Submodule.subtype J).lTensor S t = z := by
  let q := Ideal.Quotient.mkₐ R I
  have hq : Algebra.TensorProduct.map (AlgHom.id R S) q z = 0 := by
    apply hinj
    funext x
    have hx := DFunLike.congr_fun (S.tensorEval_comp_map_coeff q x) z
    change S.tensorEval (B ⧸ I) x (Algebra.TensorProduct.map (AlgHom.id R S) q z) =
      q (S.tensorEval B x z) at hx
    rw [tensorEvalPi_apply, hx, map_zero, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz x)
  have he : Function.Exact (Submodule.subtype J) q.toLinearMap := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext b
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker := (lTensor_exact S he (Ideal.Quotient.mkₐ_surjective R I)).linearMap_ker_eq
  have hmem : z ∈ LinearMap.ker (q.toLinearMap.lTensor S) := hq
  rw [hker] at hmem
  exact hmem

/-- Under injectivity with quotient coefficients, the ideal-valued part of the original
algebra evaluator's range is exactly the image of the native module comparison on `S ⊗ I`,
viewed in `B` by the ideal inclusion. -/
theorem mem_range_tensorEvalPi_ideal_iff
    (hinj : Function.Injective (S.tensorEvalPi (B ⧸ I))) (g : X → B) :
    (g ∈ Set.range (S.tensorEvalPi B) ∧ ∀ x, g x ∈ I) ↔
      ∃ t : S ⊗[R] J, ∀ x, (idealEval t x : B) = g x := by
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨t, rfl⟩ := S.exists_idealTensor_of_tensorEvalPi_mem I hinj z hz
    exact ⟨t, fun x ↦ (S.tensorEvalPi_lTensor_idealSubtype I t x).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨⟨(Submodule.subtype J).lTensor S t, funext fun x ↦
      (S.tensorEvalPi_lTensor_idealSubtype I t x).trans (ht x)⟩, fun x ↦ ?_⟩
    rw [← ht x]
    exact (idealEval t x).property

end Subalgebra
