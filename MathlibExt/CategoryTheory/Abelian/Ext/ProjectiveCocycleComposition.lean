/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCocycleLift

/-!
# Positive-degree projective cocycles and native Ext composition

Lift the first cocycle to the actual middle projective resolution and
compose it with the second cocycle. The class of this actual cocycle is
the native Yoneda product. Cancellation of the middle augmentation in
localized shifted morphisms proves this equality; it is not an input.

Different actual lifts give the same class. The construction also gives
a computation of products of existing Ext classes, independent of both
chosen resolutions. Ext-smallness, category and morphism universes are
kept separate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian Localization

universe w v u r

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {a b c : ℕ}

/-- The native Ext class of a Hom-complex cohomology class on the supplied resolution. -/
abbrev fromCohomologyClass
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)) :
    Ext.{w} X Y a := P.extEquivCohomologyClass.symm x

/-- The native Ext class of an actual projective cocycle. -/
def fromCocycle (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)) :
    Ext.{w} X Y a := P.fromCohomologyClass (CohomologyClass.mk x)

/-- Native extMk is exactly the class of its existing to-single cocycle. -/
theorem fromCocycle_toSingleMk (f : P.complex.X a ⟶ Y)
    (hf : P.complex.d (a + 1) a ≫ f = 0) :
    P.fromCocycle
      (Cocycle.toSingleMk ((P.cochainComplexXIso (-a) a rfl).hom ≫ f)
        (by simp) (-(a + 1)) (by omega)
        (by simp [P.cochainComplex_d _ _ _ _ rfl rfl, Category.assoc, hf])) =
      P.extMk f (a + 1) rfl hf := rfl

/-- The augmentation characterization of the native projective Ext comparison. -/
theorem augmentation_comp_fromCohomologyClass
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)) :
    (SmallShiftedHom.mk₀ (HomologicalComplex.quasiIso C (.up ℤ)) 0 rfl P.π').comp
        (P.fromCohomologyClass x) (add_zero (a : ℤ)) = x.toSmallShiftedHom := by
  change (SmallShiftedHom.precompEquiv P.π'
      (show HomologicalComplex.quasiIso C (.up ℤ) P.π' by
        rw [HomologicalComplex.mem_quasiIso_iff]
        infer_instance))
    ((SmallShiftedHom.precompEquiv P.π'
      (show HomologicalComplex.quasiIso C (.up ℤ) P.π' by
        rw [HomologicalComplex.mem_quasiIso_iff]
        infer_instance)).symm x.toSmallShiftedHom) = _
  exact Equiv.apply_symm_apply _ _

/-- Cancellation of the actual middle augmentation identifies cohomology composition
with native Ext.comp. -/
theorem fromCohomologyClass_comp
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (a : ℤ))
    (y : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    P.fromCohomologyClass (x.comp y (by omega)) =
      (P.fromCohomologyClass (x.postcomp Q.π')).comp (Q.fromCohomologyClass y) h := by
  apply (SmallShiftedHom.precompEquiv P.π'
    (show HomologicalComplex.quasiIso C (.up ℤ) P.π' by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance)).injective
  change (SmallShiftedHom.mk₀ _ 0 rfl P.π').comp
      (P.fromCohomologyClass (x.comp y (by omega))) (add_zero (c : ℤ)) =
    (SmallShiftedHom.mk₀ _ 0 rfl P.π').comp
      ((P.fromCohomologyClass (x.postcomp Q.π')).comp
        (Q.fromCohomologyClass y) (by omega)) (add_zero (c : ℤ))
  rw [augmentation_comp_fromCohomologyClass, CohomologyClass.toSmallShiftedHom_comp]
  rw [← SmallShiftedHom.comp_assoc (SmallShiftedHom.mk₀ _ 0 rfl P.π')
      (P.fromCohomologyClass (x.postcomp Q.π')) (Q.fromCohomologyClass y)
      (add_zero (a : ℤ)) (show (b : ℤ) + a = c by omega) (by omega)]
  rw [augmentation_comp_fromCohomologyClass, CohomologyClass.toSmallShiftedHom_postcomp]
  rw [SmallShiftedHom.comp_assoc x.toSmallShiftedHom (SmallShiftedHom.mk₀ _ 0 rfl Q.π')
      (Q.fromCohomologyClass y) (zero_add (a : ℤ)) (add_zero (b : ℤ)) (by omega),
    augmentation_comp_fromCohomologyClass]

/-- The actual composed cocycle, for any actual lift of its first factor. -/
def productCocycleOfLift
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) : Cocycle P.cochainComplex ((singleFunctor C 0).obj Z) (c : ℤ) :=
  f.cocycle.comp y (by omega)

/-- The Ext class computed by an actual projective cocycle lift. -/
def productOfLift
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) : Ext.{w} X Z c := P.fromCocycle (P.productCocycleOfLift Q f y h)

/-- Every actual lift computes the native product of the represented Ext classes. -/
theorem productOfLift_eq_comp
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    P.productOfLift Q f y h = (P.fromCocycle x).comp (Q.fromCocycle y) h := by
  change P.fromCohomologyClass (CohomologyClass.mk (f.cocycle.comp y (by omega))) = _
  rw [← CohomologyClass.comp_mk_mk, fromCohomologyClass_comp,
    CohomologyClass.postcomp_mk, f.augmentation_class]
  rfl

/-- The composed cohomology class is independent of the actual lift. -/
theorem productCocycleOfLift_class_independent
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f g : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    CohomologyClass.mk (P.productCocycleOfLift Q f y h) =
      CohomologyClass.mk (P.productCocycleOfLift Q g y h) := by
  change CohomologyClass.mk (f.cocycle.comp y (by omega)) =
    CohomologyClass.mk (g.cocycle.comp y (by omega))
  rw [← CohomologyClass.comp_mk_mk, ← CohomologyClass.comp_mk_mk, f.class_eq g]

/-- The Ext computation is independent of the chosen actual cocycle lift. -/
theorem productOfLift_independent
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f g : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) : P.productOfLift Q f y h = P.productOfLift Q g y h :=
  (P.productOfLift_eq_comp Q f y h).trans (P.productOfLift_eq_comp Q g y h).symm

/-- Choose a genuine middle-resolution lift and compute the product of two supplied cocycles. -/
def productOfCocycles
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) : Ext.{w} X Z c :=
  P.productOfLift Q (P.chooseCocycleLift Q x) y h

/-- The chosen-lift computation agrees with the native positive-degree Yoneda product. -/
theorem productOfCocycles_eq_comp
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    P.productOfCocycles Q x y h = (P.fromCocycle x).comp (Q.fromCocycle y) h :=
  P.productOfLift_eq_comp Q (P.chooseCocycleLift Q x) y h

/-- Compute a product of existing Ext classes through their actual projective cohomology models. -/
def computedProduct (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) (h : a + b = c) :
    Ext.{w} X Z c :=
  P.fromCohomologyClass
    ((P.cohomologyLift Q (P.extEquivCohomologyClass x)).comp
      (Q.extEquivCohomologyClass y) (by omega))

/-- The resolution-model computation is the native Ext product. -/
theorem computedProduct_eq_comp (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b)
    (h : a + b = c) : P.computedProduct Q x y h = x.comp y h := by
  rw [computedProduct, fromCohomologyClass_comp, cohomologyLift_postcomp]
  simp only [fromCohomologyClass, Equiv.symm_apply_apply]

/-- Both supplied projective resolutions can be changed without changing the computed product. -/
theorem computedProduct_resolution_independent
    (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y)
    (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) (h : a + b = c) :
    P.computedProduct Q x y h = P'.computedProduct Q' x y h :=
  (P.computedProduct_eq_comp Q x y h).trans (P'.computedProduct_eq_comp Q' x y h).symm

/-- Cohomologous first and second representatives give the same computed product. -/
theorem productOfCocycles_representative_independent
    (x x' : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y y' : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (hx : CohomologyClass.mk x = CohomologyClass.mk x')
    (hy : CohomologyClass.mk y = CohomologyClass.mk y') (h : a + b = c) :
    P.productOfCocycles Q x y h = P.productOfCocycles Q x' y' h := by
  rw [productOfCocycles_eq_comp, productOfCocycles_eq_comp]
  change (P.fromCohomologyClass (CohomologyClass.mk x)).comp
      (Q.fromCohomologyClass (CohomologyClass.mk y)) h = _
  rw [hx, hy]

end CategoryTheory.ProjectiveResolution
