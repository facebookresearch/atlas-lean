/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtNaturality
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtRingMap

/-!
# Actual left-module principal Ext change of rings

Native double-opposite restriction commutes with a ring map on the
original module elements. It transports the actual regular degree maps
and the principal quotient map. Exact restriction of left coefficients
and native Ext pullback then give the actual left-module comparison.

For right-regular `a` and `f(a)`, the original positive connecting class
of `m` maps to the class of the same coefficient. Its scalar-action
cokernel reader is the identity, and the map is an earned isomorphism.
No preservation of projectives by general ring restriction is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v w t

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

/-- Native ring-equivalence restriction commutes with scalar restriction on the same elements. -/
def leftRestrictionIso (N : ModuleCat.{max uR uS v} Sᵐᵒᵖᵐᵒᵖ) :
    (leftOppositeEquivalence.{uR, max uR uS v} R).functor.obj
        ((ModuleCat.restrictScalars f.op.op).obj N) ≅
      (ModuleCat.restrictScalars f).obj
        ((leftOppositeEquivalence.{uS, max uR uS v} S).functor.obj N) where
  hom := ModuleCat.ofHom
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inv := ModuleCat.ofHom
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

/-- The original linear morphism is unchanged through both native restriction routes. -/
@[reassoc]
theorem leftRestrictionIso_naturality {N N' : ModuleCat.{max uR uS v} Sᵐᵒᵖᵐᵒᵖ}
    (g : N ⟶ N') :
    (leftOppositeEquivalence.{uR, max uR uS v} R).functor.map
        ((ModuleCat.restrictScalars f.op.op).map g) ≫ (leftRestrictionIso f N').hom =
      (leftRestrictionIso f N).hom ≫ (ModuleCat.restrictScalars f).map
        ((leftOppositeEquivalence.{uS, max uR uS v} S).functor.map g) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The actual regular left degree map is the native ring map in original coordinates. -/
def leftRegularRingMap : leftRegular.{uR, max uR uS v} R ⟶
    (ModuleCat.restrictScalars f).obj (leftRegular.{uS, max uR uS v} S) :=
  (leftOppositeEquivalence.{uR, max uR uS v} R).functor.map
      (regularRingHom.{uR, uS, v} f.op) ≫
    (leftRestrictionIso f (rightRegular.{uS, max uR uS v} Sᵐᵒᵖ)).hom

/-- The native left regular map applies the original ring map to the original carrier. -/
theorem leftRegularRingMap_apply (x : leftRegular.{uR, max uR uS v} R) :
    ((leftRegularRingMap.{uR, uS, v} f).hom x).down.unop.unop = f x.down.unop.unop := rfl

/-- The actual left differentials commute because `f(x*a)=f(x)*f(a)`. -/
@[reassoc]
theorem leftRegularRingMap_differential (a : R) :
    leftDifferential.{uR, max uR uS v} R a ≫ leftRegularRingMap f =
      leftRegularRingMap f ≫ (ModuleCat.restrictScalars f).map
        (leftDifferential.{uS, max uR uS v} S (f a)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  apply MulOpposite.unop_injective
  change f (x.down.unop.unop * a) = f x.down.unop.unop * f a
  exact f.map_mul _ _

/-- The actual principal left quotient map is induced by the existing opposite-ring quotient map. -/
def leftQuotientRingMap (a : R) :
    leftQuotient.{uR, max uR uS v} R a ⟶
      (ModuleCat.restrictScalars f).obj (leftQuotient.{uS, max uR uS v} S (f a)) :=
  (leftOppositeEquivalence.{uR, max uR uS v} R).functor.map
      (quotientRightRingMap.{uR, uS, v} f.op (op a)) ≫
    (leftRestrictionIso f (quotient.{uS, max uR uS v} Sᵐᵒᵖ (op (f a)))).hom

/-- The actual left quotient map retains the original augmentation of the regular presentation. -/
@[reassoc]
theorem leftQuotientRingMap_π (a : R) :
    (leftSequence.{uR, max uR uS v} R a).g ≫ leftQuotientRingMap f a =
      leftRegularRingMap f ≫
        (ModuleCat.restrictScalars f).map (leftSequence.{uS, max uR uS v} S (f a)).g := by
  change (leftOppositeEquivalence.{uR, max uR uS v} R).functor.map
      (cokernel.π (leftMultiplication.{uR, max uR uS v} Rᵐᵒᵖ (op a))) ≫
    ((leftOppositeEquivalence.{uR, max uR uS v} R).functor.map
      (quotientRightRingMap f.op (op a)) ≫ (leftRestrictionIso f _).hom) = _
  rw [← Category.assoc, ← Functor.map_comp, quotientRightRingMap_π,
    Functor.map_comp, Category.assoc, leftRestrictionIso_naturality]
  simp only [leftRegularRingMap, leftSequence, Category.assoc]

/-- The actual ring map of the two original left-module short exact presentations. -/
def leftSequenceRingMap (a : R) :
    leftSequence.{uR, max uR uS v} R a ⟶
      (leftSequence.{uS, max uR uS v} S (f a)).map (ModuleCat.restrictScalars f) where
  τ₁ := leftRegularRingMap f
  τ₂ := leftRegularRingMap f
  τ₃ := leftQuotientRingMap f a
  comm₁₂ := (leftRegularRingMap_differential f a).symm
  comm₂₃ := (leftQuotientRingMap_π f a).symm

variable (M : ModuleCat.{max uR uS v} S)

/-- The actual native left regular Hom reader commutes with the original ring map. -/
theorem leftRegularHomFrom_ringMap (m : M) :
    leftRegularRingMap f ≫ (ModuleCat.restrictScalars f).map
        (leftRegularHomFrom.{uS, max uR uS v} S M m) =
      leftRegularHomFrom.{uR, max uR uS v} R ((ModuleCat.restrictScalars f).obj M) m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f x.down.unop.unop • m = x.down.unop.unop •
    (m : (ModuleCat.restrictScalars f).obj M)
  rfl

/-- The original scalar-action additive cokernels agree under native restriction. -/
def coefficientLeftCokernelRestrictionIso (a : R) :
    coefficientLeftCokernel S M (f a) ≅
      coefficientLeftCokernel R ((ModuleCat.restrictScalars f).obj M) a := Iso.refl _

/-- Native exact restriction and actual quotient pullback give the left Ext comparison. -/
def leftQuotientExtOneChangeOfRings (a : R) :
    AddCommGrpCat.of (Ext.{max uR uS v} (leftQuotient.{uS, max uR uS v} S (f a)) M 1) ⟶
      AddCommGrpCat.of (Ext.{max uR uS v} (leftQuotient.{uR, max uR uS v} R a)
        ((ModuleCat.restrictScalars f).obj M) 1) :=
  AddCommGrpCat.ofHom
    (((Ext.mk₀ (leftQuotientRingMap f a)).precomp ((ModuleCat.restrictScalars f).obj M)
      (zero_add 1)).comp ((ModuleCat.restrictScalars f).mapExtAddHom
        (leftQuotient.{uS, max uR uS v} S (f a)) M 1))

/-- The native left connecting class is unchanged by actual scalar restriction. -/
theorem leftQuotientExtOneChangeOfRings_class (a : R) (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) (m : M) :
    leftQuotientExtOneChangeOfRings f M a
        (leftQuotientExtOneClass S M (f a) hfa m) =
      leftQuotientExtOneClass R ((ModuleCat.restrictScalars f).obj M) a ha m := by
  let U := ModuleCat.restrictScalars f
  let hS := leftSequence_shortExact.{uS, max uR uS v} S (f a) hfa
  let hR := leftSequence_shortExact.{uR, max uR uS v} R a ha
  change (Ext.mk₀ (leftQuotientRingMap f a)).comp
    ((hS.extClass.comp (Ext.mk₀ (leftRegularHomFrom S M m)) (add_zero 1)).mapExactFunctor U)
      (zero_add 1) = _
  rw [ShortComplex.ShortExact.extClass_comp_mk₀_mapExactFunctor]
  have h := ShortComplex.ShortExact.extClass_comp_mk₀_naturality (hS.map_of_exact U)
    hR (leftSequenceRingMap f a) (U.map (leftRegularHomFrom S M m))
  simpa only [leftSequenceRingMap, leftRegularHomFrom_ringMap] using h

/-- The actual left ring comparison has the original scalar-action cokernel reader. -/
@[reassoc]
theorem leftQuotientExtOneChangeOfRings_cokernel (a : R) (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) :
    leftQuotientExtOneChangeOfRings f M a ≫
        (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj M) a ha).hom =
      (leftQuotientExtOneIso S M (f a) hfa).hom ≫
        (coefficientLeftCokernelRestrictionIso f M a).hom := by
  apply (cancel_epi (leftQuotientExtOneIso S M (f a) hfa).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientAction S (f a) M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj M) a ha).hom
      (leftQuotientExtOneChangeOfRings f M a
        ((leftQuotientExtOneIso S M (f a) hfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction S (f a) M)) m))) =
    (coefficientLeftCokernelRestrictionIso f M a).hom
      (cokernel.π (AddCommGrpCat.ofHom (coefficientAction S (f a) M)) m)
  rw [leftQuotientExtOneIso_inv_mk,
    leftQuotientExtOneChangeOfRings_class f M a ha hfa, leftQuotientExtOneIso_class]
  rfl

/-- The actual left ring comparison is an earned isomorphism of regular principal Ext groups. -/
theorem leftQuotientExtOneChangeOfRings_isIso (a : R) (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) : IsIso (leftQuotientExtOneChangeOfRings f M a) := by
  have h : leftQuotientExtOneChangeOfRings f M a =
      (leftQuotientExtOneIso S M (f a) hfa).hom ≫
        (coefficientLeftCokernelRestrictionIso f M a).hom ≫
          (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj M) a ha).inv := by
    apply (cancel_mono (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj M) a ha).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, comp_id, leftQuotientExtOneChangeOfRings_cokernel]
  rw [h]
  infer_instance

/-- Linear coefficients commute with the actual left ring comparison. -/
@[reassoc]
theorem leftQuotientExtOneChangeOfRings_coefficient (a : R) (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) {M' : ModuleCat.{max uR uS v} S} (g : M ⟶ M') :
    leftQuotientExtOneCoefficientMap S M (f a) g ≫ leftQuotientExtOneChangeOfRings f M' a =
      leftQuotientExtOneChangeOfRings f M a ≫
        leftQuotientExtOneCoefficientMap R ((ModuleCat.restrictScalars f).obj M) a
          ((ModuleCat.restrictScalars f).map g) := by
  apply (cancel_mono
    (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj M') a ha).hom).1
  simp only [Category.assoc, leftQuotientExtOneChangeOfRings_cokernel,
    leftQuotientExtOneChangeOfRings_cokernel_assoc, leftQuotientExtOneIso_coefficient,
    leftQuotientExtOneIso_coefficient_assoc, coefficientLeftCokernelRestrictionIso,
    Iso.refl_hom, comp_id, id_comp]
  rfl

end ModuleCat.RegularElement
