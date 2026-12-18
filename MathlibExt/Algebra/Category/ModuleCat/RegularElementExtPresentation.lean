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
    change
      ((leftMultiplication.{u, v} R b).hom
        ((leftMultiplication.{u, v} R r).hom (ULift.up (1 : Rᵐᵒᵖ)))).down.unop =
      ((leftMultiplication.{u, v} R s).hom
        ((leftMultiplication.{u, v} R a).hom (ULift.up (1 : Rᵐᵒᵖ)))).down.unop at hu
    change b * (r * 1) = s * (a * 1) at hu
    simpa only [mul_one] using hu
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
  let A := sequence.{u, v} R a
  let B := sequence.{u, v} R b
  let hA : A.ShortExact := sequence_shortExact R a ha
  let hB : B.ShortExact := sequence_shortExact R b hb
  let φ : A ⟶ B := principalPresentationMorphism.{u, v} R a b r s h.symm
  let k : B.X₁ ⟶ M := regularHomFrom.{u, v} R M m
  let k' : A.X₁ ⟶ M := regularHomFrom.{u, v} R M (coefficientRightAction R r M m)
  have hk : φ.τ₁ ≫ k = k' := by
    change leftMultiplication.{u, v} R r ≫ regularHomFrom.{u, v} R M m =
      regularHomFrom.{u, v} R M (coefficientRightAction R r M m)
    exact leftMultiplication_comp_regularHomFrom.{u, v} R M r m
  have hn := hA.extClass_naturality hB φ
  change (Ext.mk₀ φ.τ₃).comp (hB.extClass.comp (Ext.mk₀ k) (add_zero 1))
      (zero_add 1) = hA.extClass.comp (Ext.mk₀ k') (add_zero 1)
  calc
    _ = ((Ext.mk₀ φ.τ₃).comp hB.extClass (zero_add 1)).comp
        (Ext.mk₀ k) (add_zero 1) :=
      (Ext.comp_assoc (Ext.mk₀ φ.τ₃) hB.extClass (Ext.mk₀ k) rfl rfl rfl).symm
    _ = (hA.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp
        (Ext.mk₀ k) (add_zero 1) :=
      congrArg (fun e : Ext.{max u v} A.X₃ B.X₁ 1 => e.comp (Ext.mk₀ k) (add_zero 1))
        hn.symm
    _ = hA.extClass.comp ((Ext.mk₀ φ.τ₁).comp (Ext.mk₀ k) (zero_add 0))
        (add_zero 1) :=
      Ext.comp_assoc hA.extClass (Ext.mk₀ φ.τ₁) (Ext.mk₀ k) rfl rfl rfl
    _ = hA.extClass.comp (Ext.mk₀ (φ.τ₁ ≫ k)) (add_zero 1) := by
      simp only [Ext.mk₀_comp_mk₀]
    _ = _ :=
      congrArg (fun f : A.X₁ ⟶ M => hA.extClass.comp (Ext.mk₀ f) (add_zero 1)) hk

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
  have h₀ :
      (extFunctorObj.{max u v} (C := ModuleCat.{max u v} Rᵐᵒᵖ)
        (sequence.{u, v} R a).X₁ 0).map (𝟙 M) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ M
  have h₁ :
      (extFunctorObj.{max u v} (C := ModuleCat.{max u v} Rᵐᵒᵖ)
        (sequence.{u, v} R a).X₃ 1).map (𝟙 M) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ M
  have hc := m.comm₂₃.symm
  simp only [m, φ, ShortComplex.ShortExact.extPresentationMap,
    principalPresentationMorphism_τ₁, principalPresentationMorphism_τ₃,
    sequence, quotient, ShortComplex.cokernelSequence] at hc
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using hc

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
  let E := extFunctor.{max u v} (C := ModuleCat.{max u v} Rᵐᵒᵖ) 1
  have h := congrArg (fun t => t.app M) (E.map_id (Opposite.op (quotient.{u, v} R a)))
  simpa only [E, quotientExtOnePullback, principalQuotientMap_id, op_id, NatTrans.id_app,
    extFunctor, extFunctorObj]
    using! h

/-- Contravariance reverses the order of the actual successive presentation maps. -/
@[reassoc]
theorem quotientExtOnePullback_comp (a b c r s t u : R)
    (h : b * r = s * a) (h' : c * t = u * b) :
    quotientExtOnePullback.{u, v} R M b c t u h' ≫
        quotientExtOnePullback.{u, v} R M a b r s h =
      quotientExtOnePullback.{u, v} R M a c (t * r) (u * s)
        (rightPresentation_comp_condition R a b c r s t u h h') := by
  let E := extFunctor.{max u v} (C := ModuleCat.{max u v} Rᵐᵒᵖ) 1
  let p : quotient.{u, v} R a ⟶ quotient.{u, v} R b :=
    principalQuotientMap.{u, v} R a b r s h.symm
  let q : quotient.{u, v} R b ⟶ quotient.{u, v} R c :=
    principalQuotientMap.{u, v} R b c t u h'.symm
  let k : quotient.{u, v} R a ⟶ quotient.{u, v} R c :=
    principalQuotientMap.{u, v} R a c (t * r) (u * s)
      (rightPresentation_comp_condition R a b c r s t u h h').symm
  have hpq : p ≫ q = k := by
    exact principalQuotientMap_comp.{u, v} R a b c r s t u h.symm h'.symm
  have hop : q.op ≫ p.op = k.op :=
    (show (p ≫ q).op = q.op ≫ p.op from op_comp).symm.trans
      (congrArg Quiver.Hom.op hpq)
  have hE : E.map q.op ≫ E.map p.op = E.map k.op :=
    (E.map_comp q.op p.op).symm.trans (congrArg E.map hop)
  change (E.map q.op).app M ≫ (E.map p.op).app M = (E.map k.op).app M
  exact congrArg (fun t => t.app M) hE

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
