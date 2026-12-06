/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Reduction of commutative algebras

Over any commutative base ring `R`, the quotient by the nilpotent elements is left adjoint to
inclusion of the reduced commutative `R`-algebras. The base ring itself need not be reduced.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{v} R}

/-- The map induced by an algebra homomorphism on the quotients by the nilradicals. -/
def reductionMap (f : A ⟶ B) :
    of R (A ⧸ nilradical A) ⟶ of R (B ⧸ nilradical B) :=
  ofHom (Ideal.quotientMapₐ (nilradical B) f.hom fun _ hx ↦
    mem_nilradical.mpr ((mem_nilradical.mp hx).map f.hom))

/-- On representatives, the map of nilradical quotients is induced by the original map. -/
@[simp] theorem reductionMap_mk (f : A ⟶ B) (x : A) :
    reductionMap f (Ideal.Quotient.mk (nilradical A) x) =
      Ideal.Quotient.mk (nilradical B) (f x) := rfl

/-- Quotient by the nilradical as a functor on commutative `R`-algebras. -/
def reductionFunctor (R : Type u) [CommRing R] : CommAlgCat.{v} R ⥤ CommAlgCat.{v} R where
  obj A := of R (A ⧸ nilradical A)
  map f := reductionMap f
  map_id A := by
    apply hom_ext
    apply Ideal.Quotient.algHom_ext
    ext x
    rfl
  map_comp f g := by
    apply hom_ext
    apply Ideal.Quotient.algHom_ext
    ext x
    rfl

/-- The natural quotient homomorphism from an algebra to its reduction. -/
def reductionUnit (R : Type u) [CommRing R] : 𝟭 (CommAlgCat.{v} R) ⟶ reductionFunctor R where
  app A := ofHom (Ideal.Quotient.mkₐ R (nilradical A))
  naturality _ _ _ := hom_ext (AlgHom.ext fun _ ↦ rfl)

/-- The reduction unit sends an element to its residue class modulo the nilradical. -/
@[simp] theorem reductionUnit_app_apply (x : A) :
    (reductionUnit R).app A x = Ideal.Quotient.mk (nilradical A) x := rfl

/-- The quotient by the nilradical is reduced. -/
instance isReduced_reduction (A : CommAlgCat.{v} R) :
    IsReduced ((reductionFunctor R).obj A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (⊥ : Ideal A))

instance epi_reductionUnit_app (A : CommAlgCat.{v} R) : Epi ((reductionUnit R).app A) :=
  ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective

/-- The nilradical quotient lift of `f : A ⟶ B` to the reduced algebra `B`, formed with
`Ideal.Quotient.liftₐ`. On a residue class represented by `a : A`, it takes the value `f a`. -/
def reductionLift [IsReduced B] (f : A ⟶ B) : (reductionFunctor R).obj A ⟶ B :=
  ofHom (Ideal.Quotient.liftₐ (nilradical A) f.hom fun _ hx ↦
    IsReduced.eq_zero _ ((mem_nilradical.mp hx).map f.hom))

/-- The descended map of a residue class is the value of the original map on a representative. -/
@[simp] theorem reductionLift_mk [IsReduced B] (f : A ⟶ B) (x : A) :
    reductionLift f (Ideal.Quotient.mk (nilradical A) x) = f x := rfl

/-- The descended map factors the original map through the quotient homomorphism. -/
@[reassoc (attr := simp)] theorem reductionUnit_comp_lift [IsReduced B] (f : A ⟶ B) :
    (reductionUnit R).app A ≫ reductionLift f = f :=
  hom_ext (Ideal.Quotient.liftₐ_comp _ _ _)

/-- Maps from the reduction to a reduced algebra correspond bijectively to maps from the original
algebra, by precomposition with the quotient map. -/
def reductionHomEquiv (A B : CommAlgCat.{v} R) [IsReduced B] :
    ((reductionFunctor R).obj A ⟶ B) ≃ (A ⟶ B) where
  toFun f := (reductionUnit R).app A ≫ f
  invFun f := reductionLift f
  left_inv f := (cancel_epi ((reductionUnit R).app A)).mp
    (reductionUnit_comp_lift ((reductionUnit R).app A ≫ f))
  right_inv f := reductionUnit_comp_lift f

/-- The full subcategory of reduced commutative `R`-algebras. -/
abbrev Reduced (R : Type u) [CommRing R] :=
  ObjectProperty.FullSubcategory (fun A : CommAlgCat.{v} R ↦ IsReduced A)

/-- The inclusion of reduced algebras into commutative algebras. -/
abbrev reducedInclusion (R : Type u) [CommRing R] : Reduced.{u, v} R ⥤ CommAlgCat.{v} R :=
  ObjectProperty.ι _

/-- Reduction with its reduced codomain retained in the target category. -/
def reductionReflector (R : Type u) [CommRing R] : CommAlgCat.{v} R ⥤ Reduced.{u, v} R :=
  ObjectProperty.lift _ (reductionFunctor R) (fun _ ↦ inferInstance)

/-- Reducing the quotient homomorphism gives the quotient homomorphism of the reduced algebra. -/
theorem reductionFunctor_map_unit (A : CommAlgCat.{v} R) :
    (reductionFunctor R).map ((reductionUnit R).app A) =
      (reductionUnit R).app ((reductionFunctor R).obj A) := by
  apply hom_ext
  apply Ideal.Quotient.algHom_ext
  ext x
  rfl

/-- The nilradical quotient is left adjoint to inclusion of reduced commutative algebras. -/
def reductionAdjunction (R : Type u) [CommRing R] :
    reductionReflector.{u, v} R ⊣ reducedInclusion.{u, v} R where
  unit := reductionUnit R
  counit :=
    { app := fun B ↦ by
        letI : IsReduced B.obj := B.property
        exact ObjectProperty.homMk
          (reductionLift (𝟙 B.obj) : (reductionFunctor R).obj B.obj ⟶ B.obj)
      naturality := fun B C f ↦ by
        let : IsReduced B.obj := B.property
        let : IsReduced C.obj := C.property
        apply ObjectProperty.hom_ext
        change (reductionFunctor R).map f.hom ≫ reductionLift (𝟙 C.obj) =
          reductionLift (𝟙 B.obj) ≫ f.hom
        apply (cancel_epi ((reductionUnit R).app B.obj)).mp
        rw [← Category.assoc, ← (reductionUnit R).naturality f.hom, Functor.id_map,
          Category.assoc, reductionUnit_comp_lift (𝟙 C.obj)]
        exact (Category.comp_id f.hom).trans
          (((reductionUnit_comp_lift_assoc (𝟙 B.obj) f.hom).trans
            (Category.id_comp f.hom)).symm) }
  left_triangle_components A := by
    apply ObjectProperty.hom_ext
    change (reductionFunctor R).map ((reductionUnit R).app A) ≫
      reductionLift (𝟙 ((reductionFunctor R).obj A)) = 𝟙 ((reductionFunctor R).obj A)
    rw [reductionFunctor_map_unit]
    exact reductionUnit_comp_lift (𝟙 ((reductionFunctor R).obj A))
  right_triangle_components B := by
    let : IsReduced B.obj := B.property
    exact reductionUnit_comp_lift (𝟙 B.obj)

/-- The unit of the reduction adjunction is the natural nilradical quotient map. -/
theorem reductionAdjunction_unit (R : Type u) [CommRing R] :
    (reductionAdjunction.{u, v} R).unit = reductionUnit R := rfl

/-- For a reduced algebra the quotient map is invertible, with inverse the descent of the
identity map. -/
instance isIso_reductionUnit_app (A : CommAlgCat.{v} R) [IsReduced A] :
    IsIso ((reductionUnit R).app A) where
  out := by
    refine ⟨(reductionLift (𝟙 A) : (reductionFunctor R).obj A ⟶ A), ?_, ?_⟩
    · exact reductionUnit_comp_lift (𝟙 A)
    · apply (cancel_epi ((reductionUnit R).app A)).mp
      rw [← Category.assoc, reductionUnit_comp_lift (𝟙 A)]
      exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The natural isomorphism from double nilradical reduction to single reduction. Its inverse at
`A` is `(reductionUnit R).app A_red`, where `A_red` is the reduction of `A`. Its forward map is
`reductionLift (𝟙 A_red)`, sending the residue class of `a : A_red` to `a`. -/
noncomputable def reductionIdempotence (R : Type u) [CommRing R] :
    reductionFunctor.{u, v} R ⋙ reductionFunctor R ≅ reductionFunctor R := by
  let η₂ := Functor.whiskerLeft (reductionFunctor.{u, v} R) (reductionUnit R)
  haveI (A : CommAlgCat.{v} R) : IsIso (η₂.app A) :=
    inferInstanceAs (IsIso ((reductionUnit R).app ((reductionFunctor R).obj A)))
  haveI : IsIso η₂ := NatIso.isIso_of_isIso_app _
  exact (asIso η₂).symm

end CommAlgCat

namespace DualNumber

/-- Every algebra map out of the dual numbers into a reduced algebra is the augmentation
followed by the target's algebra map: the square-zero generator must map to zero. -/
theorem algHom_eq_comp_fstHom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [IsReduced A] (f : DualNumber R →ₐ[R] A) :
    f = (Algebra.ofId R A).comp (TrivSqZeroExt.fstHom R R R) := by
  apply DualNumber.algHom_ext
  have hε : IsNilpotent (DualNumber.eps : DualNumber R) := ⟨2, DualNumber.eps_pow_two⟩
  exact (IsReduced.eq_zero _ (hε.map f)).trans (map_zero (Algebra.ofId R A)).symm

end DualNumber
