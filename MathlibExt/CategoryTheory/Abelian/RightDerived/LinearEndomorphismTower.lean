/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit
public import MathlibExt.LinearAlgebra.Sequential.TriangularCokernel
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Linear endomorphism towers and augmented difference cokernels

The native categorical product is compared with the tuple module using
its actual projections. Negating the reverse difference gives the
standard sequential difference over an arbitrary ring. The original
augmented triangular cokernel consequently computes the native first
right-derived limit, with its extraction and quotient maps retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.LinearEndomorphismTower

universe u

variable {R M N : Type u} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{u} R) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

def tower (σ : M →ₗ[R] M) : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
  Functor.ofOpSequence (fun _ => ModuleCat.ofHom σ)

@[simp]
theorem tower_transition (σ : M →ₗ[R] M) (n : ℕ) :
    (tower σ).map (homOfLE (Nat.le_succ n)).op = ModuleCat.ofHom σ :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

def productIso (σ : M →ₗ[R] M) :
    ModuleCat.of R (ℕ → M) ≅ sequentialProduct (tower σ) :=
  (ModuleCat.piIsoPi (fun _ : ℕ => ModuleCat.of R M)).symm

@[reassoc, simp]
theorem productIso_projection (σ : M →ₗ[R] M) (n : ℕ) :
    (productIso σ).hom ≫ Pi.π (fun n : ℕ => (tower σ).obj (op n)) n =
      ModuleCat.ofHom (LinearMap.proj n : (ℕ → M) →ₗ[R] M) :=
  ModuleCat.piIsoPi_inv_kernel_ι _ n

def differenceMorphism (σ : M →ₗ[R] M) :
    ModuleCat.of R (ℕ → M) ⟶ ModuleCat.of R (ℕ → M) :=
  ModuleCat.ofHom (-LinearMap.SequentialTriangular.reverseDifference σ)

@[reassoc]
theorem difference_native_square (σ : M →ₗ[R] M) :
    differenceMorphism σ ≫ (productIso σ).hom =
      (productIso σ).hom ≫ sequentialDifference (tower σ) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, productIso_projection, Category.assoc,
    sequentialDifference_π, comp_sub, ← Category.assoc, productIso_projection,
    productIso_projection_assoc, tower_transition]
  ext x
  change -(σ (x (n + 1)) - x n) = x n - σ (x (n + 1))
  exact neg_sub _ _

def differenceCokernelIsoLimOne (σ : M →ₗ[R] M) :
    cokernel (differenceMorphism σ) ≅ sequentialLimOne (tower σ) :=
  cokernel.mapIso _ _ (productIso σ) (productIso σ) (difference_native_square σ)

@[reassoc]
theorem differenceCokernelIsoLimOne_projection (σ : M →ₗ[R] M) :
    cokernel.π (differenceMorphism σ) ≫ (differenceCokernelIsoLimOne σ).hom =
      (productIso σ).hom ≫ sequentialLimOneπ (tower σ) := by
  simp only [differenceCokernelIsoLimOne, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc, sequentialLimOneπ]

def differenceCokernelIsoRightDerived (σ : M →ₗ[R] M) :
    cokernel (differenceMorphism σ) ≅
      ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj (tower σ) :=
  differenceCokernelIsoLimOne σ ≪≫ (sequentialLimOneIsoRightDerived (tower σ)).symm

@[reassoc]
theorem differenceCokernelIsoRightDerived_projection (σ : M →ₗ[R] M) :
    cokernel.π (differenceMorphism σ) ≫ (differenceCokernelIsoRightDerived σ).hom =
      (productIso σ).hom ≫ sequentialRightDerivedOneπ (tower σ) := by
  dsimp only [differenceCokernelIsoRightDerived, Iso.trans_hom, Iso.symm_hom,
    sequentialRightDerivedOneπ]
  rw [← Category.assoc, differenceCokernelIsoLimOne_projection, Category.assoc]

def negativeTupleIso : ModuleCat.of R (ℕ → M) ≅ ModuleCat.of R (ℕ → M) where
  hom := ModuleCat.ofHom (-LinearMap.id)
  inv := ModuleCat.ofHom (-LinearMap.id)
  hom_inv_id := by ext x; change -(-x) = x; exact neg_neg x
  inv_hom_id := by ext x; change -(-x) = x; exact neg_neg x

def reverseToStandardCokernelIso (σ : M →ₗ[R] M) :
    cokernel (LinearMap.SequentialTriangular.reverseDifferenceMorphism σ) ≅
      cokernel (differenceMorphism σ) :=
  cokernel.mapIso _ _ (Iso.refl _) negativeTupleIso (by
    ext x
    change -(LinearMap.SequentialTriangular.reverseDifference σ x) =
      (-LinearMap.SequentialTriangular.reverseDifference σ) x
    rfl)

@[reassoc]
theorem reverseToStandardCokernelIso_projection (σ : M →ₗ[R] M) :
    cokernel.π (LinearMap.SequentialTriangular.reverseDifferenceMorphism σ) ≫
        (reverseToStandardCokernelIso σ).hom =
      (negativeTupleIso (R := R) (M := M)).hom ≫ cokernel.π (differenceMorphism σ) := by
  simp only [reverseToStandardCokernelIso, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc]

def reverseCokernelIsoRightDerived (σ : M →ₗ[R] M) :
    cokernel (LinearMap.SequentialTriangular.reverseDifferenceMorphism σ) ≅
      ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj (tower σ) :=
  reverseToStandardCokernelIso σ ≪≫ differenceCokernelIsoRightDerived σ

@[reassoc]
theorem reverseCokernelIsoRightDerived_projection (σ : M →ₗ[R] M) :
    cokernel.π (LinearMap.SequentialTriangular.reverseDifferenceMorphism σ) ≫
        (reverseCokernelIsoRightDerived σ).hom =
      (negativeTupleIso (R := R) (M := M)).hom ≫ (productIso σ).hom ≫
        sequentialRightDerivedOneπ (tower σ) := by
  dsimp only [reverseCokernelIsoRightDerived, Iso.trans_hom]
  rw [← Category.assoc, reverseToStandardCokernelIso_projection,
    Category.assoc, differenceCokernelIsoRightDerived_projection]

/-- The comparison uses the existing augmented operator and its actual
scalar elimination. Its reverse difference is normalized by a proved
negative tuple isomorphism before the native derived comparison. -/
def augmentedCokernelIsoRightDerived (σ : M →ₗ[R] M) (τ : R →ₗ[R] M) :
    cokernel (LinearMap.SequentialTriangular.previousMorphism σ τ) ≅
      ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj (tower σ) :=
  LinearMap.SequentialTriangular.cokernelIso σ τ ≪≫ reverseCokernelIsoRightDerived σ

@[reassoc]
theorem augmentedCokernelIsoRightDerived_projection (σ : M →ₗ[R] M) (τ : R →ₗ[R] M) :
    cokernel.π (LinearMap.SequentialTriangular.previousMorphism σ τ) ≫
        (augmentedCokernelIsoRightDerived σ τ).hom =
      ModuleCat.ofHom (LinearMap.SequentialTriangular.extractTail τ) ≫
        (negativeTupleIso (R := R) (M := M)).hom ≫ (productIso σ).hom ≫
          sequentialRightDerivedOneπ (tower σ) := by
  dsimp only [augmentedCokernelIsoRightDerived, Iso.trans_hom,
    LinearMap.SequentialTriangular.cokernelIso]
  rw [← Category.assoc, LinearMap.SequentialTriangular.toTailCokernel_projection,
    Category.assoc, reverseCokernelIsoRightDerived_projection]

def towerMap (e : M →ₗ[R] N) (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N)
    (hσ : e.comp σ = σ'.comp e) : tower σ ⟶ tower σ' :=
  NatTrans.ofOpSequence (fun _ => ModuleCat.ofHom e) (by
    intro n
    rw [tower_transition, tower_transition]
    ext x
    exact congrArg (fun f : M →ₗ[R] N => f x) hσ)

@[simp]
theorem towerMap_app (e : M →ₗ[R] N) (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N)
    (hσ : e.comp σ = σ'.comp e) (n : ℕ) :
    (towerMap e σ σ' hσ).app (op n) = ModuleCat.ofHom e := rfl

@[reassoc]
theorem tupleMap_productIso (e : M →ₗ[R] N) (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N)
    (hσ : e.comp σ = σ'.comp e) :
    ModuleCat.ofHom (LinearMap.SequentialTriangular.tailMap e) ≫ (productIso σ').hom =
      (productIso σ).hom ≫ sequentialProductMap (towerMap e σ σ' hσ) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, productIso_projection, Category.assoc,
    sequentialProductMap_π, ← Category.assoc, productIso_projection]
  ext x
  rfl

def differenceCokernelMap (e : M →ₗ[R] N) (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N)
    (hσ : e.comp σ = σ'.comp e) :
    cokernel (differenceMorphism σ) ⟶ cokernel (differenceMorphism σ') :=
  cokernel.map _ _ (ModuleCat.ofHom (LinearMap.SequentialTriangular.tailMap e))
    (ModuleCat.ofHom (LinearMap.SequentialTriangular.tailMap e)) (by
      ext x n
      change e (-(σ (x (n + 1)) - x n)) = -(σ' (e (x (n + 1))) - e (x n))
      rw [map_neg, map_sub, ← LinearMap.comp_apply, hσ]
      rfl)

@[reassoc]
theorem differenceCokernelMap_projection (e : M →ₗ[R] N)
    (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N) (hσ : e.comp σ = σ'.comp e) :
    cokernel.π (differenceMorphism σ) ≫ differenceCokernelMap e σ σ' hσ =
      ModuleCat.ofHom (LinearMap.SequentialTriangular.tailMap e) ≫
        cokernel.π (differenceMorphism σ') := by
  simp only [differenceCokernelMap, cokernel.map, cokernel.π_desc]

@[reassoc]
theorem differenceCokernelIsoRightDerived_naturality (e : M →ₗ[R] N)
    (σ : M →ₗ[R] M) (σ' : N →ₗ[R] N) (hσ : e.comp σ = σ'.comp e) :
    differenceCokernelMap e σ σ' hσ ≫ (differenceCokernelIsoRightDerived σ').hom =
      (differenceCokernelIsoRightDerived σ).hom ≫
        ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
          (towerMap e σ σ' hσ) := by
  apply (cancel_epi (cokernel.π (differenceMorphism σ))).mp
  rw [differenceCokernelMap_projection_assoc, differenceCokernelIsoRightDerived_projection,
    differenceCokernelIsoRightDerived_projection_assoc,
    ← sequentialRightDerivedOneπ_naturality]
  rw [← Category.assoc, tupleMap_productIso, Category.assoc]

end CategoryTheory.Limits.LinearEndomorphismTower
