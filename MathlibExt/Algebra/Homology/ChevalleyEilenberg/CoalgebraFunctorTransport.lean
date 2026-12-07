/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Coalgebra
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationFunctor

/-!
# Functor transport of the exterior Lie coderivation

The exterior boundary, primitive coproduct and grade involution give
the signed coderivation equations in the existing universe module
category. An additive oplax monoidal functor preserves the boundary
square, its oddness, the zero counit and the coproduct equation.
Isomorphism and monoidal natural-isomorphism comparisons preserve the
same equations with their actual transported maps.

The scalar, Lie-carrier and receiving-category universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.SignedCoderivation
open scoped TensorProduct

universe u v uD vD

namespace ChevalleyEilenberg.FunctorTransport

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "C" => ModuleCat.UniverseScalarRestriction.Modules.{u, v} R
local notation "E" => ExteriorAlgebra R L

/-- The exterior carrier in the canonical universe module category. -/
abbrev exteriorObject : C := ModuleCat.of R E

/-- The categorical exterior Lie boundary. -/
def boundaryHom : exteriorObject R L ⟶ exteriorObject R L := ModuleCat.ofHom (boundary R L)

/-- The categorical grade involution of the exterior algebra. -/
def parityHom : exteriorObject R L ⟶ exteriorObject R L :=
  ModuleCat.ofHom (CliffordAlgebra.involute : E →ₐ[R] E).toLinearMap

/-- The categorical primitive exterior coproduct. -/
def coproductHom : exteriorObject R L ⟶ exteriorObject R L ⊗ exteriorObject R L :=
  ModuleCat.ofHom (ExteriorAlgebra.coproduct R L)

/-- The counit uses the existing lifted regular unit. -/
def counitHom : exteriorObject R L ⟶ 𝟙_ C :=
  ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R).symm.toLinearMap.comp
      (ExteriorAlgebra.algebraMapInv : E →ₐ[R] R).toLinearMap)

/-- The categorical boundary retains the original coefficient values. -/
@[simp] theorem boundaryHom_apply (a : E) : (boundaryHom R L).hom a = boundary R L a := rfl

/-- The categorical parity map retains the grade-involution values. -/
@[simp] theorem parityHom_apply (a : E) :
    (parityHom R L).hom a = CliffordAlgebra.involute a := rfl

/-- The coproduct adapter retains the existing exterior coproduct values. -/
@[simp] theorem coproductHom_apply (a : E) :
    (coproductHom R L).hom a = ExteriorAlgebra.coproduct R L a := rfl

/-- The counit is the carrier lift of the native exterior augmentation. -/
@[simp] theorem counitHom_apply (a : E) :
    (counitHom R L).hom a =
      ULift.up ((ExteriorAlgebra.algebraMapInv : E →ₐ[R] R) a) := rfl

/-- The signed categorical tensor boundary is the existing CE tensor boundary. -/
theorem tensorEnd_boundaryHom :
    tensorEnd (parityHom R L) (boundaryHom R L) = ModuleCat.ofHom (tensorBoundary R L) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change boundary R L a ⊗ₜ[R] b + CliffordAlgebra.involute a ⊗ₜ[R] boundary R L b = _
  exact (tensorBoundary_tmul R L a b).symm

/-- The categorical boundary is square-zero. -/
theorem boundaryHom_square : boundaryHom R L ≫ boundaryHom R L = 0 := by
  apply ModuleCat.hom_ext
  exact boundary_comp_boundary R L

/-- The grade involution is an involution in the universe module category. -/
theorem parityHom_square : parityHom R L ≫ parityHom R L = 𝟙 (exteriorObject R L) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact CliffordAlgebra.involute_involute a

/-- The categorical parity and boundary anticommute. -/
theorem boundaryHom_odd : parityHom R L ≫ boundaryHom R L = -(boundaryHom R L ≫ parityHom R L) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact boundary_involute R L a

/-- The categorical counit annihilates the boundary. -/
theorem boundaryHom_counit : boundaryHom R L ≫ counitHom R L = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change ULift.up ((ExteriorAlgebra.algebraMapInv : E →ₐ[R] R) (boundary R L a)) = 0
  rw [augmentation_boundary R L]
  rfl

/-- The categorical primitive coproduct satisfies the signed coderivation equation. -/
theorem boundaryHom_comul :
    boundaryHom R L ≫ coproductHom R L =
      coproductHom R L ≫ tensorEnd (parityHom R L) (boundaryHom R L) := by
  rw [tensorEnd_boundaryHom]
  apply ModuleCat.hom_ext
  exact coproduct_comp_boundary R L

/-- The exterior tensor boundary is square-zero in the canonical module category. -/
theorem categorical_tensorBoundary_square :
    tensorEnd (parityHom R L) (boundaryHom R L) ≫
      tensorEnd (parityHom R L) (boundaryHom R L) = 0 :=
  tensorEnd_square _ _ (boundaryHom_square R L) (boundaryHom_odd R L)

section ReceivingFunctor

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]

/-- The image CE boundary is square-zero under an additive functor. -/
theorem mapped_boundary_square : F.map (boundaryHom R L) ≫ F.map (boundaryHom R L) = 0 :=
  map_square F _ (boundaryHom_square R L)

/-- The image grade involution is still an involution. -/
theorem mapped_parity_square :
    F.map (parityHom R L) ≫ F.map (parityHom R L) = 𝟙 (F.obj (exteriorObject R L)) :=
  map_involution F _ (parityHom_square R L)

/-- The image parity and image boundary retain the exterior oddness equation. -/
theorem mapped_boundary_odd :
    F.map (parityHom R L) ≫ F.map (boundaryHom R L) =
      -(F.map (boundaryHom R L) ≫ F.map (parityHom R L)) :=
  map_odd F _ _ (boundaryHom_odd R L)

/-- The image CE boundary annihilates the oplax image of the exterior counit. -/
theorem mapped_boundary_counit :
    F.map (boundaryHom R L) ≫ (F.map (counitHom R L) ≫ Functor.OplaxMonoidal.η F) = 0 :=
  map_counit F _ _ (boundaryHom_counit R L)

/-- The oplax image of the exterior coproduct satisfies the image coderivation equation. -/
theorem mapped_boundary_comul :
    F.map (boundaryHom R L) ≫
        (F.map (coproductHom R L) ≫ Functor.OplaxMonoidal.δ F _ _) =
      (F.map (coproductHom R L) ≫ Functor.OplaxMonoidal.δ F _ _) ≫
        tensorEnd (F.map (parityHom R L)) (F.map (boundaryHom R L)) :=
  map_comul F _ _ _ (boundaryHom_comul R L)

/-- The image tensor boundary remains square-zero. -/
theorem mapped_tensorBoundary_square :
    tensorEnd (F.map (parityHom R L)) (F.map (boundaryHom R L)) ≫
      tensorEnd (F.map (parityHom R L)) (F.map (boundaryHom R L)) = 0 :=
  map_tensorEnd_square F _ _ (boundaryHom_square R L) (boundaryHom_odd R L)

end ReceivingFunctor

section ObjectComparison

variable {Y : C} (e : exteriorObject R L ≅ Y)

/-- An isomorphic exterior carrier has the conjugated square-zero boundary. -/
theorem conjugated_boundary_square :
    conjugate e (boundaryHom R L) ≫ conjugate e (boundaryHom R L) = 0 :=
  conjugate_square e _ (boundaryHom_square R L)

/-- Isomorphism transport preserves the zero-counit equation. -/
theorem conjugated_boundary_counit :
    conjugate e (boundaryHom R L) ≫ (e.inv ≫ counitHom R L) = 0 :=
  conjugate_counit e _ _ (boundaryHom_counit R L)

/-- Isomorphism transport preserves the exterior coderivation equation. -/
theorem conjugated_boundary_comul :
    conjugate e (boundaryHom R L) ≫
        (e.inv ≫ coproductHom R L ≫ (e.hom ⊗ₘ e.hom)) =
      (e.inv ≫ coproductHom R L ≫ (e.hom ⊗ₘ e.hom)) ≫
        tensorEnd (conjugate e (parityHom R L)) (conjugate e (boundaryHom R L)) :=
  conjugate_comul e _ _ _ (boundaryHom_comul R L)

end ObjectComparison

end ChevalleyEilenberg.FunctorTransport
