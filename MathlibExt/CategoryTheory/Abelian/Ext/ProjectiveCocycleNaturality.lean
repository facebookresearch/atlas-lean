/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCocycleComposition

/-!
# Naturality and coherence of projective cocycle products

The comparison respects actual coefficient maps and actual morphisms of
projective resolutions. A map of the middle object can be moved between
the two cocycle factors. Iterated model products are associative through
the native degree identifications.

These are consequences of the proved comparison with native Ext.comp.
The primitive lift inputs contain only their augmentation class, not an
assumed product or naturality conclusion. Ext-smallness remains separate
from the object, morphism and scalar universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian Localization

universe w v u r

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z Z' T : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {a b c : ℕ}

/-- An actual coefficient map gives native degree-zero postcomposition on represented Ext. -/
theorem fromCohomologyClass_postcomp
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (g : Y ⟶ Z) :
    P.fromCohomologyClass (x.postcomp ((singleFunctor C 0).map g)) =
      (P.fromCohomologyClass x).comp (Ext.mk₀ g) (add_zero a) := by
  apply (SmallShiftedHom.precompEquiv P.π'
    (show HomologicalComplex.quasiIso C (.up ℤ) P.π' by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance)).injective
  change (SmallShiftedHom.mk₀ _ 0 rfl P.π').comp
      (P.fromCohomologyClass (x.postcomp ((singleFunctor C 0).map g))) _ =
    (SmallShiftedHom.mk₀ _ 0 rfl P.π').comp
      ((P.fromCohomologyClass x).comp
        (SmallShiftedHom.mk₀ _ 0 rfl ((singleFunctor C 0).map g)) _) _
  rw [augmentation_comp_fromCohomologyClass, CohomologyClass.toSmallShiftedHom_postcomp]
  rw [← SmallShiftedHom.comp_assoc (SmallShiftedHom.mk₀ _ 0 rfl P.π')
      (P.fromCohomologyClass x)
      (SmallShiftedHom.mk₀ _ 0 rfl ((singleFunctor C 0).map g))
      (add_zero (a : ℤ)) (zero_add (a : ℤ)) (by omega),
    augmentation_comp_fromCohomologyClass]

/-- An actual morphism of source resolutions gives native degree-zero precomposition. -/
theorem fromCohomologyClass_precomp_resolution
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    {P' : ProjectiveResolution X'} {f : X' ⟶ X} (α : Hom P' P f) :
    P'.fromCohomologyClass (x.precomp α.hom') =
      (Ext.mk₀ f).comp (P.fromCohomologyClass x) (zero_add a) := by
  apply (SmallShiftedHom.precompEquiv P'.π'
    (show HomologicalComplex.quasiIso C (.up ℤ) P'.π' by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance)).injective
  change (SmallShiftedHom.mk₀ _ 0 rfl P'.π').comp
      (P'.fromCohomologyClass (x.precomp α.hom')) _ =
    (SmallShiftedHom.mk₀ _ 0 rfl P'.π').comp
      ((SmallShiftedHom.mk₀ _ 0 rfl ((singleFunctor C 0).map f)).comp
        (P.fromCohomologyClass x) _) _
  rw [augmentation_comp_fromCohomologyClass, CohomologyClass.toSmallShiftedHom_precomp]
  calc
    _ = (SmallShiftedHom.mk₀ _ 0 rfl α.hom').comp
        ((SmallShiftedHom.mk₀ _ 0 rfl P.π').comp (P.fromCohomologyClass x) _) _ := by
      rw [augmentation_comp_fromCohomologyClass]
    _ = ((SmallShiftedHom.mk₀ _ 0 rfl α.hom').comp
        (SmallShiftedHom.mk₀ _ 0 rfl P.π') (zero_add 0)).comp
          (P.fromCohomologyClass x) _ :=
      (SmallShiftedHom.comp_assoc _ _ _ (zero_add 0) (add_zero (a : ℤ)) (by omega)).symm
    _ = (SmallShiftedHom.mk₀ _ 0 rfl (α.hom' ≫ P.π')).comp
        (P.fromCohomologyClass x) _ := by rw [CohomologyClass.smallShiftedHom_mk₀_comp]
    _ = (SmallShiftedHom.mk₀ _ 0 rfl (P'.π' ≫ (singleFunctor C 0).map f)).comp
        (P.fromCohomologyClass x) _ := by rw [α.hom'_comp_π']
    _ = ((SmallShiftedHom.mk₀ _ 0 rfl P'.π').comp
        (SmallShiftedHom.mk₀ _ 0 rfl ((singleFunctor C 0).map f)) (zero_add 0)).comp
          (P.fromCohomologyClass x) _ := by rw [CohomologyClass.smallShiftedHom_mk₀_comp]
    _ = _ := SmallShiftedHom.comp_assoc _ _ _ (zero_add 0) (add_zero (a : ℤ)) (by omega)

/-- The coefficient formula applies to actual cocycle representatives. -/
theorem fromCocycle_postcomp
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)) (g : Y ⟶ Z) :
    P.fromCocycle (x.postcomp ((singleFunctor C 0).map g)) =
      (P.fromCocycle x).comp (Ext.mk₀ g) (add_zero a) := by
  exact P.fromCohomologyClass_postcomp (CohomologyClass.mk x) g

/-- The source formula applies to actual cocycle representatives and actual resolution maps. -/
theorem fromCocycle_precomp_resolution
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    {P' : ProjectiveResolution X'} {f : X' ⟶ X} (α : Hom P' P f) :
    P'.fromCocycle (x.precomp α.hom') =
      (Ext.mk₀ f).comp (P.fromCocycle x) (zero_add a) := by
  exact P.fromCohomologyClass_precomp_resolution (CohomologyClass.mk x) α

/-- Source naturality of the actual projective-cocycle product. -/
theorem productOfCocycles_precomp_resolution
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {P' : ProjectiveResolution X'} {f : X' ⟶ X} (α : Hom P' P f) (h : a + b = c) :
    P'.productOfCocycles Q (x.precomp α.hom') y h =
      (Ext.mk₀ f).comp (P.productOfCocycles Q x y h) (zero_add c) := by
  rw [productOfCocycles_eq_comp, fromCocycle_precomp_resolution, productOfCocycles_eq_comp]
  exact Ext.comp_assoc _ _ _ (zero_add a) h (by omega)

/-- Coefficient naturality of the actual projective-cocycle product. -/
theorem productOfCocycles_postcomp
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (g : Z ⟶ Z') (h : a + b = c) :
    P.productOfCocycles Q x (y.postcomp ((singleFunctor C 0).map g)) h =
      (P.productOfCocycles Q x y h).comp (Ext.mk₀ g) (add_zero c) := by
  rw [productOfCocycles_eq_comp, fromCocycle_postcomp, productOfCocycles_eq_comp]
  exact (Ext.comp_assoc _ _ _ h (add_zero b) (by omega)).symm

/-- The actual middle-resolution map may be moved between the two factors. -/
theorem productOfCocycles_middle_naturality
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    {Q' : ProjectiveResolution Y'} {f : Y ⟶ Y'} (α : Hom Q Q' f)
    (y : Cocycle Q'.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    P.productOfCocycles Q' (x.postcomp ((singleFunctor C 0).map f)) y h =
      P.productOfCocycles Q x (y.precomp α.hom') h := by
  rw [productOfCocycles_eq_comp, productOfCocycles_eq_comp,
    fromCocycle_postcomp, fromCocycle_precomp_resolution]
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ h

/-- An identity-endpoint resolution change leaves the represented class unchanged. -/
theorem fromCocycle_identity_resolution
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    {P' : ProjectiveResolution X} (α : Hom P' P (𝟙 X)) :
    P'.fromCocycle (x.precomp α.hom') = P.fromCocycle x := by
  rw [fromCocycle_precomp_resolution, Ext.mk₀_id_comp]

/-- Identity-endpoint resolution maps preserve the actual computed product. -/
theorem productOfCocycles_identity_resolution
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {P' : ProjectiveResolution X} (α : Hom P' P (𝟙 X)) (h : a + b = c) :
    P'.productOfCocycles Q (x.precomp α.hom') y h = P.productOfCocycles Q x y h := by
  rw [productOfCocycles_precomp_resolution, Ext.mk₀_id_comp]

/-- Changing the actual middle resolution at identity endpoints preserves the cocycle product. -/
theorem productOfCocycles_middle_identity_resolution
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {Q' : ProjectiveResolution Y} (α : Hom Q' Q (𝟙 Y)) (h : a + b = c) :
    P.productOfCocycles Q' x (y.precomp α.hom') h = P.productOfCocycles Q x y h := by
  rw [productOfCocycles_eq_comp, productOfCocycles_eq_comp,
    fromCocycle_precomp_resolution, Ext.mk₀_id_comp]

/-- Both actual resolution maps can be used simultaneously, keeping the original cocycle classes. -/
theorem productOfCocycles_both_identity_resolutions
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {P' : ProjectiveResolution X} {Q' : ProjectiveResolution Y}
    (α : Hom P' P (𝟙 X)) (β : Hom Q' Q (𝟙 Y)) (h : a + b = c) :
    P'.productOfCocycles Q' (x.precomp α.hom') (y.precomp β.hom') h =
      P.productOfCocycles Q x y h := by
  rw [productOfCocycles_middle_identity_resolution,
    productOfCocycles_identity_resolution]

/-- Different actual chain lifts of the same source map induce the same product. -/
theorem productOfCocycles_source_lift_independent
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {P' : ProjectiveResolution X'} {f : X' ⟶ X} (α β : Hom P' P f) (h : a + b = c) :
    P'.productOfCocycles Q (x.precomp α.hom') y h =
      P'.productOfCocycles Q (x.precomp β.hom') y h := by
  rw [productOfCocycles_precomp_resolution, productOfCocycles_precomp_resolution]

/-- Different actual chain lifts of a middle-object map induce the same second-factor product. -/
theorem productOfCocycles_middle_lift_independent
    (x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ))
    {Q' : ProjectiveResolution Y'} {f : Y ⟶ Y'} (α β : Hom Q Q' f)
    (y : Cocycle Q'.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    (h : a + b = c) :
    P.productOfCocycles Q x (y.precomp α.hom') h =
      P.productOfCocycles Q x (y.precomp β.hom') h := by
  rw [productOfCocycles_eq_comp, productOfCocycles_eq_comp,
    fromCocycle_precomp_resolution, fromCocycle_precomp_resolution]

/-- Actual lifted products themselves respect a source-resolution morphism. -/
theorem productOfLift_precomp_resolution
    {x : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ)}
    (f : P.CocycleLift Q x)
    (y : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ))
    {P' : ProjectiveResolution X'} {g : X' ⟶ X} (α : Hom P' P g) (h : a + b = c) :
    P'.productOfLift Q (f.precomp P' α.hom') y h =
      (Ext.mk₀ g).comp (P.productOfLift Q f y h) (zero_add c) := by
  rw [productOfLift_eq_comp, productOfLift_eq_comp, fromCocycle_precomp_resolution]
  exact Ext.comp_assoc _ _ _ (zero_add a) h (by omega)

/-- Model products associate through three actual projective resolutions. -/
theorem computedProduct_assoc {d ab bd s : ℕ} (R : ProjectiveResolution Z)
    (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) (z : Ext.{w} Z T d)
    (hab : a + b = ab) (hbd : b + d = bd) (hs : a + b + d = s) :
    P.computedProduct R (P.computedProduct Q x y hab) z (by omega) =
      P.computedProduct Q x (Q.computedProduct R y z hbd) (by omega) := by
  rw [computedProduct_eq_comp, computedProduct_eq_comp,
    computedProduct_eq_comp, computedProduct_eq_comp]
  exact Ext.comp_assoc x y z hab hbd hs

/-- The actual computation preserves addition in the first represented class. -/
theorem computedProduct_add_left (x x' : Ext.{w} X Y a) (y : Ext.{w} Y Z b)
    (h : a + b = c) :
    P.computedProduct Q (x + x') y h = P.computedProduct Q x y h + P.computedProduct Q x' y h := by
  simp only [computedProduct_eq_comp, Ext.add_comp]

/-- The actual computation preserves addition in the second represented class. -/
theorem computedProduct_add_right (x : Ext.{w} X Y a) (y y' : Ext.{w} Y Z b)
    (h : a + b = c) :
    P.computedProduct Q x (y + y') h = P.computedProduct Q x y h + P.computedProduct Q x y' h := by
  simp only [computedProduct_eq_comp, Ext.comp_add]

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

/-- The first-factor scalar action is the native one, without restricting its universe. -/
theorem computedProduct_smul_left (r : R) (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b)
    (h : a + b = c) : P.computedProduct Q (r • x) y h = r • P.computedProduct Q x y h := by
  simp only [computedProduct_eq_comp, Ext.smul_comp]

/-- The second-factor scalar action is the native one, without changing coefficient actions. -/
theorem computedProduct_smul_right (x : Ext.{w} X Y a) (r : R) (y : Ext.{w} Y Z b)
    (h : a + b = c) : P.computedProduct Q x (r • y) h = r • P.computedProduct Q x y h := by
  simp only [computedProduct_eq_comp, Ext.comp_smul]

end Scalar

end CategoryTheory.ProjectiveResolution
