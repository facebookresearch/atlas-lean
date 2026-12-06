/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tensor evaluation with finite projective coefficients

A finite dual basis consists of vectors `bᵢ` and linear functionals `ℓᵢ` with
`∑ i, ℓᵢ(b) • bᵢ = b`. This identity gives reconstruction on tensors as well as on
point values. Tensor evaluation is therefore injective for finite projective coefficients.
For a specified finite dual basis, its range is characterized by scalar coordinate
membership in the original function subalgebra.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X B I : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (S : Subalgebra R (X → R))

/-- Apply a coefficient functional on the tensor factor, using the right tensor unitor
`S ⊗[R] R ≃ₗ[R] S` to obtain a scalar function in `S`. -/
def tensorEvalCoordinate (ℓ : B →ₗ[R] R) : S ⊗[R] B →ₗ[R] S :=
  (TensorProduct.rid R S).toLinearMap.comp (ℓ.lTensor S)

/-- Evaluation of the scalar tensor coordinate is the coefficient functional applied
to the pointwise tensor evaluation. -/
theorem tensorEvalCoordinate_apply (ℓ : B →ₗ[R] R) (z : S ⊗[R] B) (x : X) :
    (S.tensorEvalCoordinate ℓ z).val x = ℓ (S.tensorEval B x z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    change ((TensorProduct.rid R S) (ℓ.lTensor S (f ⊗ₜ[R] b))).val x = _
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, tensorEval_tmul, map_smul]
    change ℓ b * f.val x = f.val x * ℓ b
    exact mul_comm _ _
  | add z w hz hw =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, hz, hw]

section DualBasis

variable [Fintype I] (b : I → B) (ℓ : I → B →ₗ[R] R)
  (reconstruct : ∀ y : B, ∑ i, ℓ i y • b i = y)

include reconstruct in
/-- A finite dual basis reconstructs a tensor from its scalar tensor coordinates. -/
theorem sum_tensorEvalCoordinate_tmul (z : S ⊗[R] B) :
    ∑ i, S.tensorEvalCoordinate (ℓ i) z ⊗ₜ[R] b i = z := by
  induction z using TensorProduct.inductionOn with
  | tmul f y =>
    simp only [tensorEvalCoordinate, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, reconstruct]
  | add z w hz hw =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hz, hw]

include reconstruct in
/-- For a finite dual basis, the tensor evaluation range consists of the functions whose
scalar coordinates under every dual functional belong to `S`. -/
theorem mem_tensorEvalPi_range_iff_of_dualBasis (f : X → B) :
    f ∈ (S.tensorEvalPi B).range ↔ ∀ i, (fun x ↦ ℓ i (f x)) ∈ S := by
  constructor
  · rintro ⟨z, rfl⟩ i
    convert (S.tensorEvalCoordinate (ℓ i) z).property using 1
    funext x
    exact (S.tensorEvalCoordinate_apply (ℓ i) z x).symm
  · intro hf
    rw [AlgHom.mem_range]
    refine ⟨∑ i, (⟨fun x ↦ ℓ i (f x), hf i⟩ : S) ⊗ₜ[R] b i, ?_⟩
    funext x
    rw [tensorEvalPi_apply, map_sum]
    simpa only [tensorEval_tmul] using reconstruct (f x)

include reconstruct in
/-- Simultaneous tensor evaluation is injective in the presence of a finite dual basis. -/
theorem tensorEvalPi_injective_of_dualBasis : Function.Injective (S.tensorEvalPi B) := by
  intro z w h
  rw [← S.sum_tensorEvalCoordinate_tmul b ℓ reconstruct z,
    ← S.sum_tensorEvalCoordinate_tmul b ℓ reconstruct w]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  funext x
  rw [S.tensorEvalCoordinate_apply, S.tensorEvalCoordinate_apply]
  exact congrArg (ℓ i) (congrFun h x)

/-- Simultaneous evaluation gives an algebra equivalence onto its range for a finite dual
basis. Its forward map is evaluation and its inverse sums the scalar coordinate tensors. -/
def tensorEvalPiDualBasisEquiv : S ⊗[R] B ≃ₐ[R] (S.tensorEvalPi B).range :=
  AlgEquiv.ofInjective (S.tensorEvalPi B) (S.tensorEvalPi_injective_of_dualBasis b ℓ reconstruct)

/-- The forward comparison to the range is the original simultaneous evaluation map. -/
@[simp] theorem tensorEvalPiDualBasisEquiv_apply (z : S ⊗[R] B) :
    (S.tensorEvalPiDualBasisEquiv b ℓ reconstruct z).val = S.tensorEvalPi B z := rfl

/-- The inverse of the comparison sums each scalar coordinate function tensored with its
specified dual-basis vector. -/
theorem tensorEvalPiDualBasisEquiv_symm_apply (f : (S.tensorEvalPi B).range) :
    (S.tensorEvalPiDualBasisEquiv b ℓ reconstruct).symm f =
      ∑ i, (⟨fun x ↦ ℓ i (f.val x),
        (S.mem_tensorEvalPi_range_iff_of_dualBasis b ℓ reconstruct f.val).mp f.property i⟩ : S)
        ⊗ₜ[R] b i := by
  apply (S.tensorEvalPiDualBasisEquiv b ℓ reconstruct).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  symm
  funext x
  rw [tensorEvalPiDualBasisEquiv_apply, tensorEvalPi_apply, map_sum]
  simpa only [tensorEval_tmul] using reconstruct (f.val x)

end DualBasis

/-- For finitely generated projective coefficients over the base, simultaneous tensor evaluation
is injective. The coefficient module need not be free. -/
theorem tensorEvalPi_injective_of_finite_projective [Module.Finite R B] [Module.Projective R B] :
    Function.Injective (S.tensorEvalPi B) := by
  obtain ⟨n, p, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective R B
  let basis := Pi.basisFun R (Fin n)
  refine S.tensorEvalPi_injective_of_dualBasis (fun i ↦ p (basis i))
    (fun i ↦ (LinearMap.proj i).comp j) (fun y ↦ ?_)
  change ∑ i, j y i • p (basis i) = y
  simp_rw [← map_smul]
  rw [← map_sum]
  have hs : ∑ i, j y i • basis i = j y := by
    simpa only [basis, Pi.basisFun_repr] using basis.sum_repr (j y)
  rw [hs]
  exact LinearMap.congr_fun hj y

end Subalgebra
