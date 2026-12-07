/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectivePiNaturality
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor.Exact
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Limit preservation by finite-projective tensor coefficients

The existing tensor bifunctor acts on the actual coefficient module.
Its categorical product comparison is the canonical piRightHom, conjugated
by the native concrete-product charts. The finite-projective comparison
therefore earns product preservation. Flat exactness supplies equalizers,
so the same functor preserves limits whose indexing universe fits in the
module carrier universe.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w z

namespace ModuleCat.FiniteProjectiveLimits

variable {R : Type u} [CommRing R] (U : ModuleCat.{v} R)
  [Module.Finite R U] [Module.Projective R U]
  {ι : Type w} (X : ι → ModuleCat.{max w z} R)

local notation "F" => (ModuleCat.tensorBifunctorAt.{u, v, max w z} R).obj U

/-- The categorical product comparison uses the existing finite-factor
linear equivalence and the native concrete-product charts. -/
def productComparisonIso : F.obj (∏ᶜ X) ≅ ∏ᶜ (fun i => F.obj (X i)) :=
  F.mapIso (ModuleCat.piIsoPi X) ≪≫
    (TensorProduct.piRightFiniteFactor R (fun i => (X i).carrier) U).toModuleIso ≪≫
      (ModuleCat.piIsoPi (fun i => F.obj (X i))).symm

/-- The earned isomorphism has the canonical categorical comparison as
its forward map, with all original product projections. -/
theorem productComparisonIso_hom :
    (productComparisonIso U X).hom = piComparison F X := by
  apply Pi.hom_ext
  intro i
  rw [piComparison_π]
  simp only [productComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
  have h :
      (TensorProduct.piRightFiniteFactor R (fun i => (X i).carrier) U).toModuleIso.hom ≫
          ModuleCat.ofHom (LinearMap.proj i) =
        F.map (ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i)) := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro u x
    rfl
  rw [h, ← F.map_comp, ModuleCat.piIsoPi_hom_ker_subtype]

/-- Finite projectivity makes the actual categorical product comparison
invertible; its inverse is not an input hypothesis. -/
instance productComparison_isIso : IsIso (piComparison F X) := by
  rw [← productComparisonIso_hom U X]
  infer_instance

/-- Tensoring with the finite-projective coefficient preserves this
arbitrarily indexed product. -/
instance preservesProduct : PreservesLimit (Discrete.functor X) F :=
  PreservesProduct.of_iso_comparison F X

/-- The same product result applies to every diagram on the discrete
index category, without replacing its actual objects or arrows. -/
instance preservesProducts : PreservesLimitsOfShape (Discrete ι) F where
  preservesLimit {K} := by
    letI : PreservesLimit (Discrete.functor (fun i => K.obj (Discrete.mk i))) F :=
      preservesProduct U (fun i => K.obj (Discrete.mk i))
    exact preservesLimit_of_iso_diagram F (Discrete.natIsoFunctor (F := K)).symm

/-- Projectivity earns flatness, and the existing exact tensor owner
supplies homology preservation in the independent target universe. -/
instance preservesHomology : F.PreservesHomology :=
  ModuleCat.tensorBifunctorAt_obj_preservesHomology R U

/-- The same tensor functor preserves finite limits by its native
homology-preservation contract. -/
instance preservesFiniteLimits : PreservesFiniteLimits F :=
  Functor.preservesFiniteLimits_of_preservesHomology F

/-- The native exactness contract also earns finite colimit preservation,
including the cokernels used by the actual sequential lim¹ comparison. -/
instance preservesFiniteColimits : PreservesFiniteColimits F :=
  Functor.preservesFiniteColimits_of_preservesHomology F

/-- Arbitrary products and equalizers earn all limits of the stated
size. The ring and coefficient universes remain independent. -/
instance preservesLimits : PreservesLimitsOfSize.{w, w} F :=
  preservesLimits_of_preservesEqualizers_and_products F

/-- Each actual product projection is retained by the earned inverse. -/
@[reassoc]
theorem productComparisonIso_inv_projection (i : ι) :
    (productComparisonIso U X).inv ≫ F.map (Pi.π X i) =
      Pi.π (fun i => F.obj (X i)) i := by
  apply (cancel_epi (productComparisonIso U X).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    productComparisonIso_hom, piComparison_π]

end ModuleCat.FiniteProjectiveLimits
