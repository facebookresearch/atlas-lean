/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactClassReaders

/-!
# Coefficient maps and the original principal Ext class

For a left-regular element of an arbitrary ring, the existing Ext¹
computation is the additive cokernel of right multiplication on the
coefficient. Its positive Yoneda class is natural in arbitrary linear
coefficient maps. The vanishing criterion is exactly membership in the
image of that right action. The coefficient action itself is additive
and is not required to be linear over the noncommutative ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R]

/-- Unit coefficient maps induce the identity on the additive right-action cokernel. -/
@[simp]
theorem coefficientRightCokernelMap_id (a : R) (M : ModuleCat.{w} Rᵐᵒᵖ) :
    coefficientRightCokernelMap R a (𝟙 M) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  simp only [coefficientRightCokernelMap_π, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Successive linear coefficients induce the composite map on the same additive cokernel. -/
@[reassoc]
theorem coefficientRightCokernelMap_comp (a : R) {M M' M'' : ModuleCat.{w} Rᵐᵒᵖ}
    (g : M ⟶ M') (h : M' ⟶ M'') :
    coefficientRightCokernelMap R a g ≫ coefficientRightCokernelMap R a h =
      coefficientRightCokernelMap R a (g ≫ h) := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  simp only [coefficientRightCokernelMap_π_assoc, coefficientRightCokernelMap_π,
    Functor.map_comp, Category.assoc]

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The regular Hom reader retains postcomposition by an original linear coefficient map. -/
theorem regularHomFrom_postcomp (m : M) {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    regularHomFrom.{u, v} R M m ≫ g = regularHomFrom.{u, v} R M' (g.hom m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g.hom (x.down • m) = x.down • g.hom m
  exact g.hom.map_smul _ _

/-- Right linearity determines the degree-one precomposition reader as `m*r`. -/
theorem leftMultiplication_comp_regularHomFrom (r : R) (m : M) :
    leftMultiplication.{u, v} R r ≫ regularHomFrom.{u, v} R M m =
      regularHomFrom.{u, v} R M (coefficientRightAction R r M m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.down * MulOpposite.op r) • m = x.down • (MulOpposite.op r • m)
  exact mul_smul _ _ _

/-- The existing Ext functor acts covariantly on the coefficient of the principal quotient. -/
abbrev quotientExtOneCoefficientMap (a : R) {M' : ModuleCat.{max u v} Rᵐᵒᵖ}
    (g : M ⟶ M') :
    AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R a) M 1) ⟶
      AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R a) M' 1) :=
  (extFunctorObj (quotient.{u, v} R a) 1).map g

/-- The actual coefficient Ext map sends the original pushout representative to its image. -/
theorem quotientExtOneClass_coefficient (a : R) (ha : IsLeftRegular a) (m : M)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    quotientExtOneCoefficientMap.{u, v} R M a g (quotientExtOneClass.{u, v} R M a ha m) =
      quotientExtOneClass.{u, v} R M' a ha (g.hom m) := by
  change ((sequence_shortExact R a ha).extClass.comp
      (Ext.mk₀ (regularHomFrom.{u, v} R M m)) (add_zero 1)).comp
        (Ext.mk₀ g) (add_zero 1) = _
  calc
    _ = (sequence_shortExact R a ha).extClass.comp
        (Ext.mk₀ (regularHomFrom.{u, v} R M m ≫ g)) (add_zero 1) :=
      (sequence_shortExact R a ha).extClass_comp_mk₀_postcomp
        (regularHomFrom.{u, v} R M m) g
    _ = _ := by
      exact congrArg
        (fun f : rightRegular.{u, v} R ⟶ M' =>
          (sequence_shortExact R a ha).extClass.comp (Ext.mk₀ f) (add_zero 1))
        (regularHomFrom_postcomp R M m g)

/-- The actual principal Ext reader is natural in arbitrary right-linear coefficients. -/
@[reassoc]
theorem quotientExtOneIso_coefficient (a : R) (ha : IsLeftRegular a)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    quotientExtOneCoefficientMap.{u, v} R M a g ≫ (quotientExtOneIso.{u, v} R M' a ha).hom =
      (quotientExtOneIso.{u, v} R M a ha).hom ≫ coefficientRightCokernelMap R a g := by
  apply (cancel_epi (quotientExtOneIso.{u, v} R M a ha).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (quotientExtOneIso.{u, v} R M' a ha).hom
      (quotientExtOneCoefficientMap.{u, v} R M a g
        ((quotientExtOneIso.{u, v} R M a ha).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m))) =
    coefficientRightCokernelMap R a g
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m)
  rw [quotientExtOneIso_inv_mk, quotientExtOneClass_coefficient, quotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom (coefficientRightCokernelMap_π R a g) m).symm

/-- A class vanishes exactly when its coefficient extends across the right-module differential. -/
theorem quotientExtOneClass_eq_zero_iff (a : R) (ha : IsLeftRegular a) (m : M) :
    quotientExtOneClass.{u, v} R M a ha m = 0 ↔
      ∃ n : M, coefficientRightAction R a M n = m := by
  let hS := sequence_shortExact.{u, v} R a ha
  change hS.extClass.comp (Ext.mk₀ (regularHomFrom.{u, v} R M m)) (add_zero 1) = 0 ↔ _
  refine (hS.extClass_comp_mk₀_eq_zero_iff
    (regularHomFrom.{u, v} R M m)).trans ?_
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨regularHomEquiv R M l, ?_⟩
    calc
      _ = regularHomEquiv R M (leftMultiplication.{u, v} R a ≫ l) :=
        (regularHomEquiv_leftMultiplication R M a l).symm
      _ = regularHomEquiv R M (regularHomFrom.{u, v} R M m) := congrArg _ hl
      _ = m := by
        change (1 : Rᵐᵒᵖ) • m = m
        exact one_smul _ _
  · rintro ⟨n, hn⟩
    refine ⟨regularHomFrom.{u, v} R M n, ?_⟩
    change leftMultiplication.{u, v} R a ≫ regularHomFrom.{u, v} R M n =
      regularHomFrom.{u, v} R M m
    rw [leftMultiplication_comp_regularHomFrom, hn]

/-- A zero coefficient right action makes every nonzero original coefficient a nonzero Ext class. -/
theorem quotientExtOneClass_ne_zero_of_action_zero (a : R) (ha : IsLeftRegular a)
    (hzero : coefficientRightAction R a M = 0) (m : M) (hm : m ≠ 0) :
    quotientExtOneClass.{u, v} R M a ha m ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (quotientExtOneClass_eq_zero_iff R M a ha m).1 h
  rw [hzero] at hn
  exact hm hn.symm

/-- The original zero coefficient gives the zero positive Yoneda class. -/
@[simp]
theorem quotientExtOneClass_zero (a : R) (ha : IsLeftRegular a) :
    quotientExtOneClass.{u, v} R M a ha 0 = 0 :=
  (quotientExtOneClass_eq_zero_iff R M a ha 0).2 ⟨0, map_zero _⟩

/-- Native coefficient identities act as the identity on Ext¹. -/
@[simp]
theorem quotientExtOneCoefficientMap_id (a : R) :
    quotientExtOneCoefficientMap.{u, v} R M a (𝟙 M) = 𝟙 _ := CategoryTheory.Functor.map_id _ _

/-- Native coefficient composition acts as composition on the same original Ext group. -/
@[reassoc]
theorem quotientExtOneCoefficientMap_comp (a : R)
    {M' M'' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') (h : M' ⟶ M'') :
    quotientExtOneCoefficientMap.{u, v} R M a g ≫ quotientExtOneCoefficientMap R M' a h =
      quotientExtOneCoefficientMap.{u, v} R M a (g ≫ h) :=
  (Functor.map_comp _ _ _).symm

/-- An independently sized original coefficient map uses the existing native common lift. -/
@[reassoc]
theorem quotientExtOneIsoAt_coefficient (a : R) (ha : IsLeftRegular a)
    {N N' : ModuleCat.{w} Rᵐᵒᵖ} (g : N ⟶ N') :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    quotientExtOneCoefficientMap.{u, max w t} R (L.obj N) a (L.map g) ≫
        (quotientExtOneIsoAt.{u, w, t} R a ha N').hom =
      (quotientExtOneIsoAt.{u, w, t} R a ha N).hom ≫
        coefficientRightCokernelMap R a (L.map g) :=
  quotientExtOneIso_coefficient.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj N) a ha
      ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).map g)

end ModuleCat.RegularElement
