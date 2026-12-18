/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEnoughInjectives
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Cofree inverse sequences are acyclic for the limit functor

For an abelian category C, right Kan extension from discrete families indexed by ℕᵒᵖ is exact:
its value at n is a finite product of the original coefficients through n. The restriction
functor preserves monomorphisms, so its right adjoint also preserves injective objects.

If C has enough injectives and exact countable products, a mapped injective resolution computes
the right-derived limit of every cofree family. The native right-Kan-extension limit comparison
identifies the composite functor with the exact discrete product functor. Consequently every
positive right-derived limit vanishes on a cofree family. No exactness of inverse limits is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The cofree family functor preserves finite limits because it is right adjoint to restriction.
-/
instance sequentialCofree_preservesFiniteLimits :
    PreservesFiniteLimits (discreteCofreeFunctor (I := ℕᵒᵖ) C) := by
  infer_instance

/-- The cofree family functor is additive; its right adjoint structure preserves zero morphisms
and binary products. -/
instance sequentialCofree_additive :
    (discreteCofreeFunctor (I := ℕᵒᵖ) C).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The product chart at an inverse-sequence index commutes with an arbitrary coefficient map.
-/
@[reassoc]
theorem sequentialCofreeObjIso_naturality {V W : Discrete ℕᵒᵖ ⥤ C} (α : V ⟶ W)
    (i : ℕᵒᵖ) :
    ((discreteCofreeFunctor (I := ℕᵒᵖ) C).map α).app i ≫
        (discreteCofreeObjIso C W i).hom =
      (discreteCofreeObjIso C V i).hom ≫
        Pi.map (fun p : discreteCofreeIndex i => α.app (Discrete.mk p.1)) := by
  apply Pi.hom_ext
  intro p
  rw [Category.assoc, discreteCofreeObjIso_hom_π, Category.assoc, Pi.map_π,
    discreteCofreeObjIso_hom_π_assoc]
  change ((discreteCofreeFunctor (I := ℕᵒᵖ) C).map α).app i ≫
      ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj W).map p.2 ≫
        ((discreteCofreeInclusion ℕᵒᵖ).ranCounit.app W).app (Discrete.mk p.1) =
    ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V).map p.2 ≫
      ((discreteCofreeInclusion ℕᵒᵖ).ranCounit.app V).app (Discrete.mk p.1) ≫
        α.app (Discrete.mk p.1)
  calc
    _ = ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V).map p.2 ≫
        (((discreteCofreeFunctor (I := ℕᵒᵖ) C).map α).app p.1 ≫
          ((discreteCofreeInclusion ℕᵒᵖ).ranCounit.app W).app (Discrete.mk p.1)) := by
      rw [← Category.assoc,
        ← ((discreteCofreeFunctor (I := ℕᵒᵖ) C).map α).naturality p.2, Category.assoc]
    _ = _ := congrArg
      (fun f => ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V).map p.2 ≫ f)
      (congr_app ((discreteCofreeInclusion ℕᵒᵖ).ranCounit.naturality α)
        (Discrete.mk p.1))

/-- Cofree inverse sequences preserve epimorphisms: each component is a finite product of the
original coefficient epimorphisms. -/
instance sequentialCofree_preservesEpimorphisms :
    (discreteCofreeFunctor (I := ℕᵒᵖ) C).PreservesEpimorphisms where
  preserves {V W} α hα := by
    letI : Epi α := hα
    apply (NatTrans.epi_iff_epi_app _).2
    intro i
    letI : Finite (discreteCofreeIndex i) :=
      Finite.of_equiv (Fin (i.unop + 1)) (sequentialPrefixArrowEquiv i.unop)
    haveI (p : discreteCofreeIndex i) : Epi (α.app (Discrete.mk p.1)) := by
      infer_instance
    haveI : Epi ((discreteCofreeObjIso C V i).hom ≫
        Pi.map (fun p : discreteCofreeIndex i => α.app (Discrete.mk p.1))) := by
      infer_instance
    exact epi_of_epi_fac (sequentialCofreeObjIso_naturality C α i)

/-- The cofree family functor preserves homology. Its right adjoint structure preserves kernels,
and the finite product charts give preservation of epimorphisms. -/
instance sequentialCofree_preservesHomology :
    (discreteCofreeFunctor (I := ℕᵒᵖ) C).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The cofree family functor also preserves finite colimits, hence is exact. -/
instance sequentialCofree_preservesFiniteColimits :
    PreservesFiniteColimits (discreteCofreeFunctor (I := ℕᵒᵖ) C) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Restriction to the coefficient family preserves monomorphisms, so its right adjoint preserves
injective objects. -/
instance sequentialCofree_preservesInjectiveObjects :
    (discreteCofreeFunctor (I := ℕᵒᵖ) C).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sequentialDiscreteInclusion.ranAdjunction C)

/-- Mapping a coefficient injective resolution through the exact cofree functor gives an actual
injective resolution of the cofree sequence, with the native mapped coaugmentation. -/
def sequentialCofreeMapInjectiveResolution {V : Discrete ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution V) :
    InjectiveResolution ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V) where
  cocomplex :=
    ((discreteCofreeFunctor (I := ℕᵒᵖ) C).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex
  injective n := by
    change Injective ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj (I.cocomplex.X n))
    infer_instance
  ι := (HomologicalComplex.singleMapHomologicalComplex
      (discreteCofreeFunctor (I := ℕᵒᵖ) C) (ComplexShape.up ℕ) 0).inv.app V ≫
    ((discreteCofreeFunctor (I := ℕᵒᵖ) C).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by infer_instance

section CountableProducts

variable [HasCountableProducts C]

/-- Kernels of the native sequential difference give inverse-sequence limits from countable
products, without a separate completeness hypothesis. -/
instance sequential_hasLimitsOfShape : HasLimitsOfShape ℕᵒᵖ C where
  has_limit X := hasLimit_of_sequential_product_and_kernel X

/-- The inverse-limit functor is additive, independently of exactness of inverse limits. -/
instance sequentialLimit_additive : (lim (J := ℕᵒᵖ) (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The countable discrete product functor is additive. -/
instance discreteSequentialLimit_additive :
    (lim (J := Discrete ℕᵒᵖ) (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C]

/-- The limit of a cofree family is an exact functor of its coefficients. This uses only the
native right-Kan-extension limit isomorphism and exact countable discrete products. -/
instance sequentialCofreeLimit_preservesFiniteColimits :
    PreservesFiniteColimits (discreteCofreeFunctor (I := ℕᵒᵖ) C ⋙
      lim (J := ℕᵒᵖ) (C := C)) :=
  preservesFiniteColimits_of_natIso
    ((sequentialDiscreteInclusion.ranCompLimIso (H := C)).symm)

variable [EnoughInjectives C]

/-- Enough injectives in C supply enough injectives in the discrete coefficient category. -/
instance discreteSequential_enoughInjectives : EnoughInjectives (Discrete ℕᵒᵖ ⥤ C) :=
  enoughInjectives_discrete ℕᵒᵖ

/-- The native restriction/cofree adjunction supplies enough injectives in inverse sequences. -/
instance sequential_enoughInjectives : EnoughInjectives (ℕᵒᵖ ⥤ C) :=
  enoughInjectives_sequential

/-- A specified coefficient injective resolution computes the positive right-derived limit of a
cofree family as zero. Exactness is used for the composite cofree-then-limit functor. -/
theorem sequentialCofree_isZero_rightDerived_succ_withResolution
    {V : Discrete ℕᵒᵖ ⥤ C} (I : InjectiveResolution V) (n : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (n + 1)).obj
      ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V)) := by
  let J := sequentialCofreeMapInjectiveResolution C I
  have h : (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      J.cocomplex).ExactAt (n + 1) := by
    change ((I.cocomplex.sc (n + 1)).map
      (discreteCofreeFunctor (I := ℕᵒᵖ) C ⋙ lim (J := ℕᵒᵖ) (C := C))).Exact
    exact (I.cocomplex_exactAt_succ n).map _
  exact IsZero.of_iso h.isZero_homology
    (J.isoRightDerivedObj (lim (J := ℕᵒᵖ) (C := C)) (n + 1))

/-- Every cofree coefficient family is acyclic for inverse limit under enough injectives and
exact countable products. -/
theorem sequentialCofree_isZero_rightDerived_succ (V : Discrete ℕᵒᵖ ⥤ C) (n : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (n + 1)).obj
      ((discreteCofreeFunctor (I := ℕᵒᵖ) C).obj V)) :=
  sequentialCofree_isZero_rightDerived_succ_withResolution C (injectiveResolution V) n

end CountableProducts

end CategoryTheory.Limits
