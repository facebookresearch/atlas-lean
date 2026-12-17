/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtCoefficients
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationMorphism

/-!
# Contravariant Ext maps of regular right presentations

Right linearity gives the actual square `b*r=s*a`: left multiplication
by `r`, followed by the `b` differential, equals the `a` differential
followed by left multiplication by `s`. Its native quotient map goes
from `R/aR` to `R/bR`; first Ext goes in the opposite direction.

The positive connecting-normalized coefficient map is `m ↦ m*r`.
Indeed `(m*b)*r=(m*s)*a`, so right multiplication by `r` induces the
required additive cokernel map. Successive presentation parameters
compose as `(t*r,u*s)`, and their Ext maps compose in reverse order.
The coefficient and carrier universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R]

/-- Evaluation at the actual regular-module unit recovers the scalar presentation relation. -/
theorem rightPresentation_square_iff (a b r s : R) :
    leftMultiplication.{u, v} R r ≫ leftMultiplication.{u, v} R b =
        leftMultiplication.{u, v} R a ≫ leftMultiplication.{u, v} R s ↔ b * r = s * a := by
  constructor
  · intro h
    have hh := ConcreteCategory.congr_hom h (ULift.up (1 : Rᵐᵒᵖ))
    have hu := congrArg (fun x : rightRegular.{u, v} R => x.down.unop) hh
    simpa only [ModuleCat.comp_apply, leftMultiplication_unop_apply,
      unop_one, mul_one] using hu
  · intro h
    simp only [leftMultiplication_comp, h]

/-- The actual square of coefficient right actions has the order `(m*b)*r=(m*s)*a`. -/
theorem coefficientRightPresentation_square (M : ModuleCat.{w} Rᵐᵒᵖ)
    (a b r s : R) (h : b * r = s * a) :
    AddCommGrpCat.ofHom (coefficientRightAction R b M) ≫
        AddCommGrpCat.ofHom (coefficientRightAction R r M) =
      AddCommGrpCat.ofHom (coefficientRightAction R s M) ≫
        AddCommGrpCat.ofHom (coefficientRightAction R a M) := by
  apply AddCommGrpCat.ext
  intro m
  change op r • (op b • m) = op a • (op s • m)
  rw [← mul_smul, ← mul_smul]
  change op (b * r) • m = op (s * a) • m
  rw [h]

/-- The native cokernel map goes from the `b` coefficient quotient to the `a` quotient. -/
def coefficientRightPresentationMap (M : ModuleCat.{w} Rᵐᵒᵖ)
    (a b r s : R) (h : b * r = s * a) :
    coefficientRightCokernel R b M ⟶ coefficientRightCokernel R a M :=
  cokernel.map _ _ (AddCommGrpCat.ofHom (coefficientRightAction R s M))
    (AddCommGrpCat.ofHom (coefficientRightAction R r M))
    (coefficientRightPresentation_square R M a b r s h)

/-- The actual cokernel representative is right multiplied by the first presentation scalar. -/
@[reassoc (attr := simp)]
theorem coefficientRightPresentationMap_π (M : ModuleCat.{w} Rᵐᵒᵖ)
    (a b r s : R) (h : b * r = s * a) :
    cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R b M)) ≫
        coefficientRightPresentationMap R M a b r s h =
      AddCommGrpCat.ofHom (coefficientRightAction R r M) ≫
        cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) :=
  cokernel.π_desc _ _ _

/-- A linear coefficient map commutes with the actual contravariant presentation map. -/
@[reassoc]
theorem coefficientRightPresentationMap_coefficient {M M' : ModuleCat.{w} Rᵐᵒᵖ}
    (a b r s : R) (h : b * r = s * a) (g : M ⟶ M') :
    coefficientRightCokernelMap R b g ≫ coefficientRightPresentationMap R M' a b r s h =
      coefficientRightPresentationMap R M a b r s h ≫ coefficientRightCokernelMap R a g := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R b M)))).1
  simp only [coefficientRightCokernelMap_π_assoc, coefficientRightPresentationMap_π_assoc,
    coefficientRightCokernelMap_π, coefficientRightPresentationMap_π, Category.assoc]
  apply AddCommGrpCat.ext
  intro m
  change cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M'))
      (op r • g.hom m) =
    cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M')) (g.hom (op r • m))
  rw [g.hom.map_smul]

/-- Composing actual right-module squares gives the correctly ordered scalar relation. -/
theorem rightPresentation_comp_condition (a b c r s t u : R)
    (h : b * r = s * a) (h' : c * t = u * b) : c * (t * r) = (u * s) * a :=
  (principalPresentation_comp_condition R a b c r s t u h.symm h'.symm).symm

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- Native first Ext pulls back along the actual original quotient map. -/
abbrev quotientExtOnePullback (a b r s : R) (h : b * r = s * a) :
    AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R b) M 1) ⟶
      AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R a) M 1) :=
  ((extFunctor 1).map (principalQuotientMap.{u, v} R a b r s h.symm).op).app M

/-- The positive original class maps by `m*r`, not by the degree-zero scalar. -/
theorem quotientExtOnePullback_class (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (m : M) :
    quotientExtOnePullback.{u, v} R M a b r s h (quotientExtOneClass.{u, v} R M b hb m) =
      quotientExtOneClass.{u, v} R M a ha (coefficientRightAction R r M m) := by
  let φ := principalPresentationMorphism.{u, v} R a b r s h.symm
  change (Ext.mk₀ φ.τ₃).comp ((sequence_shortExact R b hb).extClass.comp
      (Ext.mk₀ (regularHomFrom.{u, v} R M m)) (add_zero 1)) (zero_add 1) = _
  rw [ShortComplex.ShortExact.extClass_comp_mk₀_naturality
    (sequence_shortExact R b hb) (sequence_shortExact R a ha) φ]
  simp only [φ, principalPresentationMorphism_τ₁, leftMultiplication_comp_regularHomFrom]
  rfl

/-- The original positive connecting arrows commute with precomposition by `r`. -/
@[reassoc]
theorem quotientExtOnePullback_connecting (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    ((sequence_shortExact R b hb).extPresentationSequence M).g ≫
        quotientExtOnePullback.{u, v} R M a b r s h =
      ((extFunctor 0).map (leftMultiplication.{u, v} R r).op).app M ≫
        ((sequence_shortExact R a ha).extPresentationSequence M).g := by
  let φ := principalPresentationMorphism.{u, v} R a b r s h.symm
  let m := (sequence_shortExact R b hb).extPresentationMap
    (sequence_shortExact R a ha) φ (𝟙 M)
  simpa only [m, ShortComplex.ShortExact.extPresentationMap, Functor.map_id, comp_id,
    principalPresentationMorphism_τ₁, principalPresentationMorphism_τ₃] using m.comm₂₃.symm

/-- The existing cokernel reader computes the actual contravariant Ext map. -/
@[reassoc]
theorem quotientExtOnePullback_cokernel (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    quotientExtOnePullback.{u, v} R M a b r s h ≫ (quotientExtOneIso.{u, v} R M a ha).hom =
      (quotientExtOneIso.{u, v} R M b hb).hom ≫ coefficientRightPresentationMap R M a b r s h := by
  apply (cancel_epi (quotientExtOneIso.{u, v} R M b hb).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R b M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (quotientExtOneIso.{u, v} R M a ha).hom
      (quotientExtOnePullback.{u, v} R M a b r s h
        ((quotientExtOneIso.{u, v} R M b hb).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R b M)) m))) =
    coefficientRightPresentationMap R M a b r s h
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R b M)) m)
  rw [quotientExtOneIso_inv_mk,
    quotientExtOnePullback_class R M a b r s h ha hb, quotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom (coefficientRightPresentationMap_π R M a b r s h) m).symm

/-- Identity presentations give the identity native Ext pullback. -/
@[simp]
theorem quotientExtOnePullback_id (a : R) :
    quotientExtOnePullback.{u, v} R M a a 1 1 (by simp) = 𝟙 _ := by
  simp only [quotientExtOnePullback, principalQuotientMap_id, op_id,
    Functor.map_id, NatTrans.id_app]

/-- Contravariance reverses the order of the actual successive presentation maps. -/
@[reassoc]
theorem quotientExtOnePullback_comp (a b c r s t u : R)
    (h : b * r = s * a) (h' : c * t = u * b) :
    quotientExtOnePullback.{u, v} R M b c t u h' ≫
        quotientExtOnePullback.{u, v} R M a b r s h =
      quotientExtOnePullback.{u, v} R M a c (t * r) (u * s)
        (rightPresentation_comp_condition R a b c r s t u h h') := by
  simp only [quotientExtOnePullback, ← NatTrans.comp_app, ← Functor.map_comp,
    ← op_comp, principalQuotientMap_comp]

/-- Both native Ext variables retain their usual simultaneous naturality. -/
@[reassoc]
theorem quotientExtOnePullback_coefficient (a b r s : R) (h : b * r = s * a)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    quotientExtOneCoefficientMap R M b g ≫ quotientExtOnePullback R M' a b r s h =
      quotientExtOnePullback R M a b r s h ≫ quotientExtOneCoefficientMap R M a g :=
  ((extFunctor 1).map (principalQuotientMap.{u, v} R a b r s h.symm).op).naturality g

/-- An original coefficient universe uses the inherited lift and the same actual pullback. -/
abbrev quotientExtOnePullbackAt (a b r s : R) (h : b * r = s * a)
    (N : ModuleCat.{w} Rᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    AddCommGrpCat.of (Ext.{max u w t} (quotient.{u, max w t} R b) (L.obj N) 1) ⟶
      AddCommGrpCat.of (Ext.{max u w t} (quotient.{u, max w t} R a) (L.obj N) 1) :=
  quotientExtOnePullback.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj N) a b r s h

/-- The independently lifted actual pullback has the same right-action cokernel reader. -/
@[reassoc]
theorem quotientExtOnePullbackAt_cokernel (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (N : ModuleCat.{w} Rᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    quotientExtOnePullbackAt.{u, w, t} R a b r s h N ≫
        (quotientExtOneIsoAt.{u, w, t} R a ha N).hom =
      (quotientExtOneIsoAt.{u, w, t} R b hb N).hom ≫
        coefficientRightPresentationMap R (L.obj N) a b r s h :=
  quotientExtOnePullback_cokernel.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj N) a b r s h ha hb

end ModuleCat.RegularElement
