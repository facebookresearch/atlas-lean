/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingNormalizedComparison
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Ordered normalized enveloping-bar matrix values

The balanced degree-one bar word has coefficient E00, first endpoint E01,
last endpoint E10 and interior E01 in Mat₂(ℤ). Its normalized image has
coefficient E10 E00 E01 = E11. An independent matrix-entry functional on the
coefficient and unit quotient reads this image as one. Reversing the endpoints
gives zero, while replacing the interior by the identity kills its normalized
class. All inputs are formed before applying the exported comparison.
-/

noncomputable section

open CategoryTheory ModuleCat.Algebra.Hochschild MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.EnvelopingNormalizedOrderedMatrix

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private def e00 : A := !![1, 0; 0, 0]
private def e01 : A := !![0, 1; 0, 0]
private def e10 : A := !![0, 0; 1, 0]
private def e11 : A := !![0, 0; 0, 1]

private lemma ordered_product : e10 * e00 * e01 = e11 := by decide
private lemma reversed_product : e01 * e00 * e10 = 0 := by decide

private def coordinate (i j : Fin 2) : A →ₗ[ℤ] ℤ where
  toFun a := a i j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private abbrev Q := quotientCarrier ℤ A
private abbrev q : A →ₗ[ℤ] Q := (unitSubmodule ℤ A).mkQ

private def quotientCoordinate : Q →ₗ[ℤ] ℤ :=
  (unitSubmodule ℤ A).liftQ (coordinate 0 1) (by
    change Submodule.span ℤ ({1} : Set A) ≤ LinearMap.ker (coordinate 0 1)
    apply Submodule.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change (1 : A) 0 1 = 0
    rfl)

private lemma quotientCoordinate_mk (a : A) : quotientCoordinate (q a) = a 0 1 := rfl

private lemma q_one : q (1 : A) = 0 :=
  (Submodule.Quotient.mk_eq_zero (unitSubmodule ℤ A)).mpr (one_mem_unitSubmodule ℤ A)

private abbrev oneChart (B : Type*) [AddCommGroup B] [Module ℤ B] :
    TensorPower ℤ 1 B ≃ₗ[ℤ] B :=
  PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => B) (0 : Fin 1)

private def detector : A ⊗[ℤ] TensorPower ℤ 1 Q →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (coordinate 1 1) (quotientCoordinate.comp (oneChart Q).toLinearMap))

private lemma detector_tprod (m a : A) :
    detector (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => q a)) =
      m 1 1 * a 0 1 := by
  simp only [detector, LinearMap.comp_apply, TensorProduct.map_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, quotientCoordinate_mk,
    TensorProduct.lid_tmul]
  rfl

private def balancedInput (a0 a1 a2 : A) :
    (AdjacentBar.coefficientTensorComplex ℤ A A).X 1 := by
  letI := EnvelopingCoefficient.rightEnvelopingModule ℤ A A
  letI : Module ℤ (AdjacentBar.envelopingBarDegree ℤ A 1).carrier :=
    Module.compHom _ (algebraMap ℤ (AdjacentBar.EnvelopingAlgebra ℤ A))
  exact TensorProduct.Balanced.mk ℤ (AdjacentBar.EnvelopingAlgebra ℤ A) A
    (AdjacentBar.envelopingBarDegree ℤ A 1).carrier e00
      (a0 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![a1, a2])

private lemma init_pair (a b : A) : Fin.init ![a, b] = fun _ : Fin 1 => a := by
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

private lemma normalized_value (a0 a1 a2 : A) :
    ((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
        (balancedInput a0 a1 a2) =
      (a2 * e00 * a0) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => q a1) := by
  letI := EnvelopingCoefficient.rightEnvelopingModule ℤ A A
  letI : Module ℤ (AdjacentBar.envelopingBarDegree ℤ A 1).carrier :=
    Module.compHom _ (algebraMap ℤ (AdjacentBar.EnvelopingAlgebra ℤ A))
  have h := AdjacentBar.coefficientTensorNormalizedProjection_mk_tprod
    ℤ A A 1 e00 a0 ![a1, a2]
  simpa only [balancedInput, init_pair, smul_eq_mul, op_smul_eq_mul] using h

private lemma ordered_readback : detector
    (((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
      (balancedInput e01 e01 e10)) = 1 := by
  rw [normalized_value, ordered_product, detector_tprod]
  rfl

example : detector
    (((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
      (balancedInput e01 e01 e10)) = 1 := ordered_readback

example : ((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
    (balancedInput e10 e01 e01) = 0 := by
  rw [normalized_value, reversed_product, TensorProduct.zero_tmul]

example : ((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
    (balancedInput e01 (1 : A) e10) = 0 := by
  rw [normalized_value, q_one]
  have h : PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (0 : Q)) = 0 := by
    apply (oneChart Q).injective
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero]
  rw [h, TensorProduct.tmul_zero]

example : ((AdjacentBar.coefficientTensorNormalizedProjection ℤ A A).f 1).hom
    (balancedInput e01 e01 e10) ≠ 0 := by
  intro hzero
  have h := congrArg detector hzero
  rw [ordered_readback, map_zero] at h
  exact (by decide : (1 : ℤ) ≠ 0) h

end MathlibExtTest.EnvelopingNormalizedOrderedMatrix
