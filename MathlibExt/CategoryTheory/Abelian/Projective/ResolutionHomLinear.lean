/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomEquiv
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionFullyFaithful
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Additive and linear original maps of supplied resolution models

The original chain-map base factors through the native additive
homotopy-category quotient. Scalar multiples of native lifts have the
original scalar-multiplied augmentation, so native comparison makes the
object-map correspondence linear. The supplied-model functor therefore
retains the original linear structure without additional lift choices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- The original cokernel base of a sum is the sum of the original cokernel bases. -/
theorem chainBaseMap_add (u v : P.complex ⟶ Q.complex) :
    chainBaseMap P Q (u + v) = chainBaseMap P Q u + chainBaseMap P Q v := by
  rw [← resolutionHomEquiv_symm_quotient,
    (HomotopyCategory.quotient C _).map_add, resolutionHomEquiv_symm_add,
    resolutionHomEquiv_symm_quotient, resolutionHomEquiv_symm_quotient]

@[simp] theorem chainBaseMap_zero : chainBaseMap P Q (0 : P.complex ⟶ Q.complex) = 0 := by
  rw [← resolutionHomEquiv_symm_quotient, (HomotopyCategory.quotient C _).map_zero]
  exact (resolutionHomAddEquiv P Q).symm.map_zero

/-- The actual original cokernel base is an additive map of resolution chain maps. -/
def chainBaseMapAddHom : (P.complex ⟶ Q.complex) →+ (X ⟶ Y) where
  toFun := chainBaseMap P Q
  map_zero' := chainBaseMap_zero P Q
  map_add' := chainBaseMap_add P Q

@[simp] theorem chainBaseMapAddHom_apply (u : P.complex ⟶ Q.complex) :
    chainBaseMapAddHom P Q u = chainBaseMap P Q u := rfl

@[simp] theorem chainBaseMap_neg (u : P.complex ⟶ Q.complex) :
    chainBaseMap P Q (-u) = -chainBaseMap P Q u := (chainBaseMapAddHom P Q).map_neg u

variable (R : Type w) [Semiring R] [Linear R C]

/-- Native homotopy comparison retains scalar multiplication on original object maps. -/
theorem resolutionHomEquiv_smul (r : R) (f : X ⟶ Y) :
    resolutionHomEquiv P Q (r • f) = r • resolutionHomEquiv P Q f := by
  rw [resolutionHomEquiv_apply, resolutionHomEquiv_apply,
    ← (HomotopyCategory.quotient C _).map_smul]
  have h : (r • (liftHom f P Q).hom) ≫ Q.π =
      P.π ≫ (ChainComplex.single₀ C).map (r • f) := by
    rw [Linear.smul_comp, (liftHom f P Q).hom_comp_π,
      (ChainComplex.single₀ C).map_smul, Linear.comp_smul]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (r • f) _ _ (liftHom (r • f) P Q).hom_comp_π h)

/-- The actual original object-map correspondence is linear over the original ground semiring. -/
def resolutionHomLinearEquiv : (X ⟶ Y) ≃ₗ[R]
    ((HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex) where
  toAddEquiv := resolutionHomAddEquiv P Q
  map_smul' := resolutionHomEquiv_smul P Q R

/-- The same original inverse reads scalar multiplication on actual native homotopy classes. -/
theorem resolutionHomEquiv_symm_smul (r : R)
    (α : (HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex) :
    (resolutionHomEquiv P Q).symm (r • α) = r • (resolutionHomEquiv P Q).symm α :=
  (resolutionHomLinearEquiv P Q R).symm.map_smul r α

/-- The actual original chain-map base retains the original scalar multiplication. -/
theorem chainBaseMap_smul (r : R) (u : P.complex ⟶ Q.complex) :
    chainBaseMap P Q (r • u) = r • chainBaseMap P Q u := by
  rw [← resolutionHomEquiv_symm_quotient, (HomotopyCategory.quotient C _).map_smul,
    resolutionHomEquiv_symm_smul, resolutionHomEquiv_symm_quotient]

/-- The original cokernel base is a linear map of actual resolution chain maps. -/
def chainBaseMapLinearMap : (P.complex ⟶ Q.complex) →ₗ[R] (X ⟶ Y) where
  toFun := chainBaseMap P Q
  map_add' := chainBaseMap_add P Q
  map_smul' := chainBaseMap_smul P Q R

@[simp] theorem chainBaseMapLinearMap_apply (u : P.complex ⟶ Q.complex) :
    chainBaseMapLinearMap P Q R u = chainBaseMap P Q u := rfl

/-- The actual supplied-family model map retains scalar multiplication on original morphisms. -/
theorem suppliedModels_map_smul (P : ∀ X : C, ProjectiveResolution X)
    {X Y : C} (r : R) (f : X ⟶ Y) :
    (suppliedModels P).map (r • f) = r • (suppliedModels P).map f :=
  resolutionHomEquiv_smul (P X) (P Y) R r f

/-- The original supplied projective-model functor is linear by native lift homotopies. -/
theorem suppliedModels_linear (P : ∀ X : C, ProjectiveResolution X) :
    Functor.Linear R (suppliedModels P) where
  map_smul {X Y} f r := suppliedModels_map_smul R P r f

end CategoryTheory.ProjectiveResolution
