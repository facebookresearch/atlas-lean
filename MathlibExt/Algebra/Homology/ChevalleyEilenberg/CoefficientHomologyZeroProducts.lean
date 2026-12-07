/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroInputMaps
public import Mathlib.Algebra.Lie.Prod

/-!
# Actual degree-zero CE coefficient homology of products

The native coefficient projections and inclusions of two Lie modules
induce maps on actual degree-zero CE homology. Their representative
formulas prove that these maps give a linear equivalence between the
homology of the product coefficient module and the product homology
modules. The two coefficient carrier universes are independent, and no
flatness or projectivity is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (N : Type w') [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

private def fstHomology : (coefficientComplex R L (M × N)).homology 0 →ₗ[R]
    (coefficientComplex R L M).homology 0 :=
  inputMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.fst R M N) (fun _ _ => rfl)

private def sndHomology : (coefficientComplex R L (M × N)).homology 0 →ₗ[R]
    (coefficientComplex R L N).homology 0 :=
  inputMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.snd R M N) (fun _ _ => rfl)

private def inlHomology : (coefficientComplex R L M).homology 0 →ₗ[R]
    (coefficientComplex R L (M × N)).homology 0 :=
  inputMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.inl R M N) (fun x m => by
    change (⁅x, m⁆, 0) = (⁅x, m⁆, ⁅x, (0 : N)⁆)
    rw [lie_zero])

private def inrHomology : (coefficientComplex R L N).homology 0 →ₗ[R]
    (coefficientComplex R L (M × N)).homology 0 :=
  inputMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.inr R M N) (fun x n => by
    change (0, ⁅x, n⁆) = (⁅x, (0 : M)⁆, ⁅x, n⁆)
    rw [lie_zero])

/-- The actual native homology map to the two coefficient factors. -/
def productToFactors : (coefficientComplex R L (M × N)).homology 0 →ₗ[R]
    (coefficientComplex R L M).homology 0 × (coefficientComplex R L N).homology 0 :=
  (fstHomology R L M N).prod (sndHomology R L M N)

/-- The actual native homology map from the two coefficient factor inclusions. -/
def factorsToProduct :
    (coefficientComplex R L M).homology 0 × (coefficientComplex R L N).homology 0 →ₗ[R]
      (coefficientComplex R L (M × N)).homology 0 :=
  ((inlHomology R L M N).comp (LinearMap.fst R _ _)) +
    ((inrHomology R L M N).comp (LinearMap.snd R _ _))

/-- The actual product comparison reads the native classes of the two coefficient components. -/
@[simp] theorem productToFactors_classOf (m : M) (n : N) :
    productToFactors R L M N (classOf R L (M × N) (m, n)) =
      (classOf R L M m, classOf R L N n) := by
  simp only [productToFactors, LinearMap.prod_apply, fstHomology, sndHomology,
    inputMap_classOf, LinearMap.fst_apply, LinearMap.snd_apply]

/-- The actual factor inclusion map reconstructs the native class of the coefficient pair. -/
@[simp] theorem factorsToProduct_classOf (m : M) (n : N) :
    factorsToProduct R L M N (classOf R L M m, classOf R L N n) =
      classOf R L (M × N) (m, n) := by
  simp only [factorsToProduct, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, inlHomology, inrHomology,
    inputMap_classOf, LinearMap.inl_apply, LinearMap.inr_apply]
  change classMap R L (M × N) (m, 0) + classMap R L (M × N) (0, n) = _
  rw [← map_add]
  rfl

/-- The actual product comparisons are inverse on native homology of product coefficients. -/
theorem factorsToProduct_productToFactors (z : (coefficientComplex R L (M × N)).homology 0) :
    factorsToProduct R L M N (productToFactors R L M N z) = z := by
  obtain ⟨⟨m, n⟩, rfl⟩ := classMap_surjective R L (M × N) z
  rw [productToFactors_classOf, factorsToProduct_classOf]

/-- The actual product comparisons are inverse on the pair of native coefficient homology modules. -/
theorem productToFactors_factorsToProduct
    (z : (coefficientComplex R L M).homology 0 × (coefficientComplex R L N).homology 0) :
    productToFactors R L M N (factorsToProduct R L M N z) = z := by
  obtain ⟨m, hm⟩ := classMap_surjective R L M z.1
  obtain ⟨n, hn⟩ := classMap_surjective R L N z.2
  have hz : z = (classOf R L M m, classOf R L N n) := by ext <;> assumption
  rw [hz, factorsToProduct_classOf, productToFactors_classOf]

/-- Actual degree-zero CE coefficient homology preserves binary coefficient products. -/
def productEquiv : (coefficientComplex R L (M × N)).homology 0 ≃ₗ[R]
    (coefficientComplex R L M).homology 0 × (coefficientComplex R L N).homology 0 :=
  LinearEquiv.ofLinearMap (productToFactors R L M N) (factorsToProduct R L M N)
    (by ext z; exact productToFactors_factorsToProduct R L M N z)
    (by ext z; exact factorsToProduct_productToFactors R L M N z)

end ChevalleyEilenberg.CoefficientHomologyZero
