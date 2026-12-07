/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Naturality and connecting maps for principal-quotient Ext

Let a and a' be left-regular elements of a ring R. An equality a*t=s*a'
gives a map of their right-module presentations: left multiplication by t
on the relation module, left multiplication by s on the regular module,
and the induced map R/a'R → R/aR. For a right-linear coefficient map
g:M→M', the first Ext class represented by m is carried to the class
represented by g(m*t).

The coefficient-action cokernel reader respects this simultaneous source
and coefficient transport. Its positive presentation arrow is the Yoneda
product. The standard contravariant connecting map has the additional
degree-one minus sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v

namespace ModuleCat.RegularElement

variable (R : Type u) [Ring R]

/-- Composition of regular right-module left multiplications reverses the
order in which their coefficients are written. -/
theorem leftMultiplication_comp (a b : R) :
    leftMultiplication.{u, v} R a ≫ leftMultiplication.{u, v} R b =
      leftMultiplication.{u, v} R (b * a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change b * (a * x.down.unop) = (b * a) * x.down.unop
  exact (mul_assoc b a x.down.unop).symm

@[simp]
theorem leftMultiplication_one : leftMultiplication.{u, v} R 1 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  simp [leftMultiplication]

/-- The relation a*t=s*a' defines a morphism of principal quotients
R/a'R → R/aR with regular-module component left multiplication by s. -/
def quotientMap (a a' t s : R) (h : a * t = s * a') :
    quotient.{u, v} R a' ⟶ quotient.{u, v} R a :=
  cokernel.map (leftMultiplication.{u, v} R a') (leftMultiplication.{u, v} R a)
    (leftMultiplication.{u, v} R t) (leftMultiplication.{u, v} R s) (by
      rw [leftMultiplication_comp, leftMultiplication_comp, h])

/-- The induced source map keeps its regular-module representative. -/
@[reassoc]
theorem quotientMap_π (a a' t s : R) (h : a * t = s * a') :
    cokernel.π (leftMultiplication.{u, v} R a') ≫ quotientMap.{u, v} R a a' t s h =
      leftMultiplication.{u, v} R s ≫ cokernel.π (leftMultiplication.{u, v} R a) :=
  cokernel.π_desc _ _ _

/-- The identity presentation induces the identity quotient map. -/
@[simp]
theorem quotientMap_identity (a : R) (h : a * 1 = 1 * a) :
    quotientMap.{u, v} R a a 1 1 h = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  rw [quotientMap_π, leftMultiplication_one, Category.id_comp, Category.comp_id]

/-- Composition of presentation maps multiplies their relation and regular
coefficients in the order imposed by source precomposition. -/
theorem quotientMap_comp (a a' a'' t s t' s' : R)
    (h : a * t = s * a') (h' : a' * t' = s' * a'')
    (hh : a * (t * t') = (s * s') * a'') :
    quotientMap.{u, v} R a' a'' t' s' h' ≫ quotientMap.{u, v} R a a' t s h =
      quotientMap.{u, v} R a a'' (t * t') (s * s') hh := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a''))).1
  rw [← Category.assoc, quotientMap_π, Category.assoc, quotientMap_π,
    ← Category.assoc, leftMultiplication_comp, quotientMap_π]

/-- The relation a*t=s*a' supplies all three components of the corresponding
map from the a'-presentation to the a-presentation. -/
def principalPresentationMap (a a' t s : R) (h : a * t = s * a') :
    sequence.{u, v} R a' ⟶ sequence.{u, v} R a where
  τ₁ := leftMultiplication.{u, v} R t
  τ₂ := leftMultiplication.{u, v} R s
  τ₃ := quotientMap.{u, v} R a a' t s h
  comm₁₂ := by
    change leftMultiplication.{u, v} R t ≫ leftMultiplication.{u, v} R a =
      leftMultiplication.{u, v} R a' ≫ leftMultiplication.{u, v} R s
    rw [leftMultiplication_comp, leftMultiplication_comp, h]
  comm₂₃ := (quotientMap_π.{u, v} R a a' t s h).symm

variable {M M' : ModuleCat.{max u v} Rᵐᵒᵖ}

/-- Source precomposition on the relation module acts by right multiplication
by t, followed by the coefficient map g, on cokernel representatives. -/
def coefficientPresentationCokernelMap (a a' t s : R) (h : a * t = s * a')
    (g : M ⟶ M') : coefficientRightCokernel R a M ⟶ coefficientRightCokernel R a' M' :=
  cokernel.map (AddCommGrpCat.ofHom (coefficientRightAction R a M))
    (AddCommGrpCat.ofHom (coefficientRightAction R a' M'))
    (AddCommGrpCat.ofHom (g.hom.toAddMonoidHom.comp (coefficientRightAction R s M)))
    (AddCommGrpCat.ofHom (g.hom.toAddMonoidHom.comp (coefficientRightAction R t M))) (by
      apply AddCommGrpCat.ext
      intro m
      change g.hom (MulOpposite.op t • (MulOpposite.op a • m)) =
        MulOpposite.op a' • g.hom (MulOpposite.op s • m)
      rw [← g.hom.map_smul, ← mul_smul, ← mul_smul]
      have hs : MulOpposite.op t * MulOpposite.op a =
          MulOpposite.op a' * MulOpposite.op s := by
        apply MulOpposite.unop_injective
        exact h
      exact congrArg g.hom (congrArg (fun r : Rᵐᵒᵖ => r • m) hs))

/-- The simultaneous cokernel map sends [m] to [g(m*t)]. -/
@[reassoc]
theorem coefficientPresentationCokernelMap_π (a a' t s : R) (h : a * t = s * a')
    (g : M ⟶ M') :
    cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) ≫
        coefficientPresentationCokernelMap R a a' t s h g =
      AddCommGrpCat.ofHom (g.hom.toAddMonoidHom.comp (coefficientRightAction R t M)) ≫
        cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a' M')) :=
  cokernel.π_desc _ _ _

/-- Evaluation at one identifies postcomposition of regular Hom representatives
with the original coefficient map. -/
theorem regularHomFrom_comp (g : M ⟶ M') (m : M) :
    regularHomFrom R M m ≫ g = regularHomFrom R M' (g.hom m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g.hom (x.down • m) = x.down • g.hom m
  exact g.hom.map_smul x.down m

/-- Evaluation at one identifies precomposition by left multiplication by t
with right multiplication by t on the Hom representative. -/
theorem leftMultiplication_regularHomFrom (t : R) (m : M) :
    leftMultiplication.{u, v} R t ≫ regularHomFrom R M m =
      regularHomFrom R M (coefficientRightAction R t M m) := by
  apply (regularHomEquiv R M).injective
  rw [regularHomEquiv_leftMultiplication]
  change coefficientRightAction R t M ((1 : Rᵐᵒᵖ) • m) =
    (1 : Rᵐᵒᵖ) • coefficientRightAction R t M m
  simp only [one_smul]

/-- A coefficient map postcomposes the Yoneda class without any injectivity,
flatness or exactness assumption on its coefficient modules. -/
theorem quotientExtOneClass_postcomp (a : R) (ha : IsLeftRegular a)
    (g : M ⟶ M') (m : M) :
    (quotientExtOneClass R M a ha m).comp (Ext.mk₀ g) (add_zero 1) =
      quotientExtOneClass R M' a ha (g.hom m) := by
  unfold quotientExtOneClass
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, regularHomFrom_comp]

/-- A map of principal presentations precomposes the first Ext class by its
quotient map and acts by the relation-module coefficient t. -/
theorem quotientExtOneClass_precomp (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') (m : M) :
    (Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
        (quotientExtOneClass R M a ha m) (zero_add 1) =
      quotientExtOneClass R M a' ha' (coefficientRightAction R t M m) := by
  let hS := sequence_shortExact.{u, v} R a ha
  let hS' := sequence_shortExact.{u, v} R a' ha'
  let φ := principalPresentationMap.{u, v} R a a' t s h
  have hn := hS'.extClass_naturality hS φ
  change hS'.extClass.comp (Ext.mk₀ (leftMultiplication.{u, v} R t)) (add_zero 1) =
    (Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp hS.extClass (zero_add 1) at hn
  change (Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
      (hS.extClass.comp (Ext.mk₀ (regularHomFrom R M m)) (add_zero 1)) (zero_add 1) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, ← hn,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, leftMultiplication_regularHomFrom]

/-- Simultaneous source and coefficient transport carries the representative m
to g(m*t), using the map of the two short exact projective presentations. -/
theorem quotientExtOneClass_map (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a')
    (g : M ⟶ M') (m : M) :
    ((Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
        (quotientExtOneClass R M a ha m) (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) =
      quotientExtOneClass R M' a' ha' (g.hom (coefficientRightAction R t M m)) := by
  rw [quotientExtOneClass_precomp, quotientExtOneClass_postcomp]

/-- Every first Ext class has a coefficient representative in the projective
principal-quotient computation. -/
theorem quotientExtOneClass_surjective (a : R) (ha : IsLeftRegular a) :
    Function.Surjective (quotientExtOneClass R M a ha) := by
  intro e
  let E := quotientExtOneIso R M a ha
  obtain ⟨m, hm⟩ :=
    (AddCommGrpCat.epi_iff_surjective
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1 inferInstance
      (E.hom.hom e)
  apply (Iso.addCommGroupIsoToAddEquiv E).injective
  exact (quotientExtOneIso_class R M a ha m).trans hm

/-- The first Ext cokernel reader is natural simultaneously in the presentation
and in the coefficient, at their common carrier universe max(u,v). -/
@[reassoc]
theorem quotientExtOneIso_naturality (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') (g : M ⟶ M') :
    ((extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op).app M ≫
        (extFunctorObj (quotient.{u, v} R a') 1).map g ≫
        (quotientExtOneIso R M' a' ha').hom =
      (quotientExtOneIso R M a ha).hom ≫
        coefficientPresentationCokernelMap R a a' t s h g := by
  apply AddCommGrpCat.ext
  intro e
  obtain ⟨m, rfl⟩ := quotientExtOneClass_surjective R a ha e
  change (quotientExtOneIso R M' a' ha').hom.hom
      (((Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
        (quotientExtOneClass R M a ha m) (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1)) =
    (coefficientPresentationCokernelMap R a a' t s h g).hom
      ((quotientExtOneIso R M a ha).hom.hom (quotientExtOneClass R M a ha m))
  rw [quotientExtOneClass_map, quotientExtOneIso_class, quotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom
    (coefficientPresentationCokernelMap_π R a a' t s h g) m).symm

/-- The positive presentation connecting arrow sends the ordinary Hom class of
m to the same coefficient cokernel representative. -/
theorem presentation_connecting_coordinates (a : R) (ha : IsLeftRegular a) (m : M) :
    (quotientExtOneIso R M a ha).hom.hom
      (((sequence_shortExact.{u, v} R a ha).extPresentationSequence M).g.hom
        (Ext.mk₀ (regularHomFrom R M m))) =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m :=
  quotientExtOneIso_class R M a ha m

/-- The standard contravariant connecting map in degree zero to one has the
degree-one minus sign on the coefficient cokernel chart. -/
theorem connecting_coordinates (a : R) (ha : IsLeftRegular a) (m : M) :
    (quotientExtOneIso R M a ha).hom.hom
      (Ext.δ (Y := M) (sequence_shortExact.{u, v} R a ha) 0 1 rfl
        (Ext.mk₀ (regularHomFrom R M m))) =
      -(cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m := by
  simpa [Ext.δ_apply, Units.smul_def, quotientExtOneClass] using
    congrArg Neg.neg (quotientExtOneIso_class R M a ha m)

/-- The standard connecting map respects simultaneous presentation and
coefficient transport. The compatibility is that of the short exact
presentation map, with the common degree-one sign retained. -/
theorem connecting_naturality (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a')
    (g : M ⟶ M') (e : Ext (rightRegular.{u, v} R) M 0) :
    Ext.δ (Y := M') (sequence_shortExact.{u, v} R a' ha') 0 1 rfl
        (((Ext.mk₀ (leftMultiplication.{u, v} R t)).comp e (zero_add 0)).comp
          (Ext.mk₀ g) (add_zero 0)) =
      ((Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
        (Ext.δ (Y := M) (sequence_shortExact.{u, v} R a ha) 0 1 rfl e)
        (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) := by
  let hS := sequence_shortExact.{u, v} R a ha
  let hS' := sequence_shortExact.{u, v} R a' ha'
  let φ := principalPresentationMap.{u, v} R a a' t s h
  have hn := ConcreteCategory.congr_hom (hS.extPresentationMap hS' φ g).comm₂₃ e
  simpa [Ext.δ_apply, Units.smul_def] using congrArg Neg.neg hn

end ModuleCat.RegularElement
