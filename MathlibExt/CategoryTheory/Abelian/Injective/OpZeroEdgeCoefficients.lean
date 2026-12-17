/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.OpCoefficientDiagrams

/-!
# **Actual degree-zero units through ordinary op duality**

Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions
in $C^{\mathrm{op}}$. For additive $F:C\to D$, compose the native unit
$\eta_F:F\to R^0F$ with the existing right-derived op isomorphism to obtain
$\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$. Both the original source
morphisms and additive coefficient transformations retain this unit. If $X$ is
injective, $\epsilon_{F,X}$ is an isomorphism, using the native injective-point
unit theorem.

For an actual injective resolution $I$ of $X$, write
$\ell_{I,F}:FX\to Z^0(FI)$ for the mapped augmentation-to-cycles map and
$\pi_{I,F}:Z^0(FI)\to H^0(FI)$ for the native homology projection. Their composite
and the inverse right-derived computation chart compute $\eta_{F,X}$. This
description proves coefficient naturality without assuming an output square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Mapped augmentation-to-cycles coefficient square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For an actual
resolution $I$ of $X$ and $\tau:F\to G$, the native cycle map satisfies
$\ell_{I,G}\tau_X=Z^0(\tau(I))\ell_{I,F}$.

Source: derived here. -/
@[reassoc]
theorem givenZeroCycles_coefficient {X : C} (I : InjectiveResolution X) (τ : F ⟶ G) :
    τ.app X ≫ I.toRightDerivedZero' G = I.toRightDerivedZero' F ≫
      HomologicalComplex.cyclesMap
        ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) 0 := by
  apply (cancel_mono (HomologicalComplex.iCycles
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 0)).1
  simp only [Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
    HomologicalComplex.cyclesMap_i]
  rw [← Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  exact (τ.naturality (I.ι.f 0)).symm

/-- **Native degree-zero coefficient unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For every additive coefficient
transformation $\tau:F\to G$ and $X\in C$,
$\eta_{G,X}\tau_X=(R^0\tau)_X\eta_{F,X}$. The proof uses an actual injective
resolution and its mapped augmentation, cycle and homology maps.

Source: derived here. -/
@[reassoc]
theorem toRightDerivedZero_coefficient (τ : F ⟶ G) (X : C) :
    τ.app X ≫ G.toRightDerivedZero.app X =
      F.toRightDerivedZero.app X ≫ (NatTrans.rightDerived τ 0).app X := by
  let I := injectiveResolution X
  let rF := I.isoRightDerivedObj F 0
  let rG := I.isoRightDerivedObj G 0
  let ℓF := I.toRightDerivedZero' F
  let ℓG := I.toRightDerivedZero' G
  let πF := HomologicalComplex.homologyπ
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 0
  let πG := HomologicalComplex.homologyπ
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 0
  let t := (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  have hℓ : τ.app X ≫ ℓG = ℓF ≫ HomologicalComplex.cyclesMap t 0 :=
    givenZeroCycles_coefficient I τ
  have hπ : πF ≫ HomologicalComplex.homologyMap t 0 =
      HomologicalComplex.cyclesMap t 0 ≫ πG := HomologicalComplex.homologyπ_naturality t 0
  have hF : F.toRightDerivedZero.app X = ℓF ≫ πF ≫ rF.inv :=
    InjectiveResolution.toRightDerivedZero_eq I F
  have hG : G.toRightDerivedZero.app X = ℓG ≫ πG ≫ rG.inv :=
    InjectiveResolution.toRightDerivedZero_eq I G
  rw [hF, hG, InjectiveResolution.rightDerived_app_eq τ I 0]
  change τ.app X ≫ (ℓG ≫ πG ≫ rG.inv) =
    (ℓF ≫ πF ≫ rF.inv) ≫ (rF.hom ≫ HomologicalComplex.homologyMap t 0 ≫ rG.inv)
  calc
    _ = (τ.app X ≫ ℓG) ≫ πG ≫ rG.inv := by simp only [Category.assoc]
    _ = (ℓF ≫ HomologicalComplex.cyclesMap t 0) ≫ πG ≫ rG.inv := by rw [hℓ]
    _ = ℓF ≫ (HomologicalComplex.cyclesMap t 0 ≫ πG) ≫ rG.inv := by
      simp only [Category.assoc]
    _ = ℓF ≫ (πF ≫ HomologicalComplex.homologyMap t 0) ≫ rG.inv := by rw [← hπ]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Whole degree-zero coefficient unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 The original units form the
coefficient square $\tau\,;\eta_G=\eta_F\,;R^0\tau$ as natural transformations
of functors $C\to D$.

Source: derived here. -/
theorem toRightDerivedZero_coefficient_whole (τ : F ⟶ G) :
    τ ≫ G.toRightDerivedZero = F.toRightDerivedZero ≫ NatTrans.rightDerived τ 0 := by
  apply NatTrans.ext
  intro X
  exact toRightDerivedZero_coefficient τ X

/-- **Actual unop left-derived degree-zero unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For additive $F:C\to D$,
$\epsilon_F$ is the native ordinary right-derived unit followed by the existing
canonical right-derived op isomorphism in degree zero.

Source: derived here. -/
def toUnopLeftDerivedZero (F : C ⥤ D) [F.Additive] : F ⟶ (F.op.leftDerived 0).unop :=
  F.toRightDerivedZero ≫ (F.rightDerivedOpIso 0).hom

/-- **Original source naturality of the dual unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For $f:X\to Y$, the actual
unit satisfies $\epsilon_{F,Y}F(f)=(L_0F^{\mathrm{op}})^{\mathrm{unop}}(f)
\epsilon_{F,X}$.

Source: derived here. -/
@[reassoc]
theorem toUnopLeftDerivedZero_naturality (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (toUnopLeftDerivedZero F).app Y =
      (toUnopLeftDerivedZero F).app X ≫ (F.op.leftDerived 0).unop.map f :=
  (toUnopLeftDerivedZero F).naturality f

/-- **Original coefficient naturality of the dual unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For $\tau:F\to G$,
the actual degree-zero unit satisfies
$\tau\,;\epsilon_G=\epsilon_F\,;(L_0\tau^{\mathrm{op}})^{\mathrm{unop}}$.

Source: derived here. -/
theorem toUnopLeftDerivedZero_coefficient (τ : F ⟶ G) :
    τ ≫ toUnopLeftDerivedZero G =
      toUnopLeftDerivedZero F ≫ (NatTrans.leftDerived τ.op 0).unop := by
  dsimp only [toUnopLeftDerivedZero]
  rw [← Category.assoc, toRightDerivedZero_coefficient_whole, Category.assoc,
    rightDerivedOpIso_coefficient, ← Category.assoc]

/-- **Injective-point dual unit.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 If the actual object $X$ is injective, then
$\epsilon_{F,X}:FX\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}(X)$ is an isomorphism.
Only the native injective-point unit theorem and canonical op duality are used.

Source: derived here. -/
instance toUnopLeftDerivedZero_isIso (F : C ⥤ D) [F.Additive] (X : C) [Injective X] :
    IsIso ((toUnopLeftDerivedZero F).app X) := by
  change IsIso (F.toRightDerivedZero.app X ≫ (F.rightDerivedOpIso 0).hom.app X)
  infer_instance

/-- **Injective-point degree-zero chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 The actual dual unit gives
$FX\cong(L_0F^{\mathrm{op}})^{\mathrm{unop}}(X)$ whenever $X$ is injective.

Source: derived here. -/
def injectivePointOpZeroIso (F : C ⥤ D) [F.Additive] (X : C) [Injective X] :
    F.obj X ≅ (F.op.leftDerived 0).unop.obj X :=
  asIso ((toUnopLeftDerivedZero F).app X)

/-- **Injective-point coefficient readout.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F,G:C\to D$ be additive. Write $\eta_F:F\to R^0F$ for the native
unit and $\epsilon_F:F\to(L_0F^{\mathrm{op}})^{\mathrm{unop}}$ for its canonical op comparison.

 For injective $X$ and
$\tau:F\to G$, conjugating the actual dual derived coefficient map by the
earned degree-zero charts gives the original coefficient component $\tau_X$.

Source: derived here. -/
theorem injectivePointOpZeroIso_coefficient (τ : F ⟶ G) (X : C) [Injective X] :
    (injectivePointOpZeroIso F X).hom ≫ ((NatTrans.leftDerived τ.op 0).unop).app X ≫
        (injectivePointOpZeroIso G X).inv = τ.app X := by
  have h := congrArg (fun t => t.app X) (toUnopLeftDerivedZero_coefficient τ)
  change τ.app X ≫ (injectivePointOpZeroIso G X).hom =
    (injectivePointOpZeroIso F X).hom ≫ ((NatTrans.leftDerived τ.op 0).unop).app X at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.InjectiveResolution.Selected.Dual
