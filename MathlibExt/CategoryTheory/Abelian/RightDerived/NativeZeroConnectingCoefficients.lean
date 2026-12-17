/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingLeftExact

/-!
# Coefficients in the original normalized connecting map

Let $F,G:C\to D$ be additive functors between abelian categories with the
native injective resolutions and derived categories, and let $\alpha:F\to G$
be an arbitrary natural transformation. The original degree-zero derived
units satisfy $\alpha_X;u_G(X)=u_F(X);R^0\alpha_X$. Consequently the
normalized connecting maps of an actual short exact sequence satisfy
$\alpha_{S_3};\delta_G=\delta_F;R^1\alpha_{S_1}$.

The proof computes the units through the same actual injective resolution.
It uses the native cycle inclusion, homology projection and coefficient map,
then applies the exported native connecting square. No coefficient component
is assumed invertible and no vanishing premise is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **The original resolution cycle map preserves coefficients.** For an
actual injective resolution $I$ of $X$, the native maps into degree-zero
cycles satisfy $\alpha_X;u'_G=u'_F;Z^0(\alpha_I)$.

Source: derived here. -/
lemma toRightDerivedZero'_coefficient (α : F ⟶ G) {X : C}
    (I : InjectiveResolution X) :
    α.app X ≫ I.toRightDerivedZero' G = I.toRightDerivedZero' F ≫
      cyclesMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) 0 := by
  apply (cancel_mono (iCycles ((G.mapHomologicalComplex _).obj I.cocomplex) 0)).1
  rw [Category.assoc, I.toRightDerivedZero'_comp_iCycles G, Category.assoc,
    cyclesMap_i, ← Category.assoc, I.toRightDerivedZero'_comp_iCycles F]
  exact (α.naturality (I.ι.f 0)).symm

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **The actual degree-zero derived unit is coefficient-natural.** Every
natural transformation $\alpha:F\to G$ satisfies
$\alpha_X;u_G(X)=u_F(X);R^0\alpha_X$ for the native original units.

Source: derived here. -/
@[reassoc]
lemma toRightDerivedZero_coefficient (α : F ⟶ G) (X : C) :
    α.app X ≫ G.toRightDerivedZero.app X =
      F.toRightDerivedZero.app X ≫ (NatTrans.rightDerived α 0).app X := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let L := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  have hu := InjectiveResolution.toRightDerivedZero'_coefficient α I
  have hπ := homologyπ_naturality φ 0
  change K.homologyπ 0 ≫ homologyMap φ 0 = cyclesMap φ 0 ≫ L.homologyπ 0 at hπ
  rw [I.toRightDerivedZero_eq G, I.toRightDerivedZero_eq F,
    InjectiveResolution.rightDerived_app_eq α I 0]
  change α.app X ≫ (I.toRightDerivedZero' G ≫ L.homologyπ 0 ≫
      (I.isoRightDerivedObj G 0).inv) =
    (I.toRightDerivedZero' F ≫ K.homologyπ 0 ≫ (I.isoRightDerivedObj F 0).inv) ≫
      ((I.isoRightDerivedObj F 0).hom ≫ homologyMap φ 0 ≫
        (I.isoRightDerivedObj G 0).inv)
  calc
    _ = (α.app X ≫ I.toRightDerivedZero' G) ≫ L.homologyπ 0 ≫
        (I.isoRightDerivedObj G 0).inv := by simp only [Category.assoc]
    _ = (I.toRightDerivedZero' F ≫ cyclesMap φ 0) ≫ L.homologyπ 0 ≫
        (I.isoRightDerivedObj G 0).inv := by rw [hu]
    _ = I.toRightDerivedZero' F ≫ (K.homologyπ 0 ≫ homologyMap φ 0) ≫
        (I.isoRightDerivedObj G 0).inv := by
      rw [Category.assoc, ← hπ]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]

/-- **The normalized original connecting map preserves arbitrary coefficients.**
For an actual short exact $S$, one has
$\alpha_{S_3};\delta_G=\delta_F;R^1\alpha_{S_1}$.
Both connecting maps use the original degree-zero units.

Source: derived here. -/
@[reassoc]
lemma nativeRightDerivedZeroConnecting_coefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) :
    α.app S.X₃ ≫ G.nativeRightDerivedZeroConnecting S hS =
      F.nativeRightDerivedZeroConnecting S hS ≫ (NatTrans.rightDerived α 1).app S.X₁ := by
  calc
    _ = (α.app S.X₃ ≫ G.toRightDerivedZero.app S.X₃) ≫
        G.nativeRightDerivedConnecting 0 S hS := by
      rw [nativeRightDerivedZeroConnecting, Category.assoc]
    _ = (F.toRightDerivedZero.app S.X₃ ≫ (NatTrans.rightDerived α 0).app S.X₃) ≫
        G.nativeRightDerivedConnecting 0 S hS := by rw [toRightDerivedZero_coefficient]
    _ = F.toRightDerivedZero.app S.X₃ ≫
        (F.nativeRightDerivedConnecting 0 S hS ≫ (NatTrans.rightDerived α 1).app S.X₁) := by
      rw [Category.assoc, nativeRightDerivedConnecting_coefficient]
    _ = _ := by rw [nativeRightDerivedZeroConnecting, Category.assoc]

end CategoryTheory.Functor
