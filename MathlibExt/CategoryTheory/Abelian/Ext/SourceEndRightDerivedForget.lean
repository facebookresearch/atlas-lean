/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.OpDerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# **Native source-module right-derived readers through exact forgetful coefficients**

Let $C$ be abelian with injective resolutions and Ext in its hom-set universe.
For $X\in C$, the existing native source-module Coyoneda functor is
$P_X:C\to\operatorname{ModuleCat}((\operatorname{End}X)^{\mathrm{op}})$. Its
composite with the actual forgetful functor $U$ is the native group-valued
$F_X=\operatorname{Hom}_C(X,-)$.

The forgetful functor preserves kernels and cokernels by its native limit and
colimit instances. The existing Main right-derived composition comparison
therefore gives $U(R^nP_X)\cong R^nF_X$. Composing with the already-existing
ordinary op comparison or Ext comparison gives the two actual readers below.
Their triangle retains all three existing comparisons; no coefficient
preservation or model-isomorphism outcome is an input assumption.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasExt.{v} C]

/-- **Actual native source-module forgetful reader.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe, $X\in C$ and
$n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$,
$P_X=\mathrm{preadditiveCoyonedaObj}(X)$ and
$U:\operatorname{ModuleCat}(R_X)\to\operatorname{Ab}$ for the native exact forgetful functor.

 For $C$ above,
$X\in C$ and $n\in\mathbb N$, the actual forgetful functor preserves homology.
The existing right-derived composition isomorphism gives
$U(R^nP_X)\cong R^n\operatorname{Hom}_C(X,-)$, retaining the native source module.

Source: derived here. -/
def sourceEndRightDerivedForgetIso (X : C) (n : ℕ) :
    (preadditiveCoyonedaObj X).rightDerived n ⋙
        forget₂ (ModuleCat.{v} (End X)ᵐᵒᵖ) AddCommGrpCat.{v} ≅
      (preadditiveCoyoneda.obj (op X)).rightDerived n :=
  (Functor.rightDerivedCompIso (preadditiveCoyonedaObj X)
    (forget₂ (ModuleCat.{v} (End X)ᵐᵒᵖ) AddCommGrpCat.{v}) n).symm

/-- **Native source-module right-derived Ext reader.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe, $X\in C$ and
$n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$,
$P_X=\mathrm{preadditiveCoyonedaObj}(X)$ and
$U:\operatorname{ModuleCat}(R_X)\to\operatorname{Ab}$ for the native exact forgetful functor.

 For the same $C,X,n$,
compose the actual forgetful right-derived reader with the existing Main
derived Coyoneda comparison. This retains the original ordinary module-valued
right-derived object and the native Ext groups.

Source: derived here. -/
def sourceEndRightDerivedIsoExt (X : C) (n : ℕ) :
    (preadditiveCoyonedaObj X).rightDerived n ⋙
        forget₂ (ModuleCat.{v} (End X)ᵐᵒᵖ) AddCommGrpCat.{v} ≅ extFunctorObj X n :=
  sourceEndRightDerivedForgetIso X n ≪≫ rightDerivedCoyonedaIsoExtFunctorObj X n

variable [HasProjectiveResolutions Cᵒᵖ]

/-- **Native source-module right-derived op reader.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe, $X\in C$ and
$n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$,
$P_X=\mathrm{preadditiveCoyonedaObj}(X)$ and
$U:\operatorname{ModuleCat}(R_X)\to\operatorname{Ab}$ for the native exact forgetful functor.
Assume also native projective resolutions in $C^{\mathrm{op}}$.

 For the same $C,X,n$
with native projective resolutions in $C^{\mathrm{op}}$, the actual ordinary
module-valued right-derived functor is read after forgetful coefficients by
the existing opposite left-derived Coyoneda functor.

Source: derived here. -/
def sourceEndRightDerivedOpIso (X : C) (n : ℕ) :
    (preadditiveCoyonedaObj X).rightDerived n ⋙
        forget₂ (ModuleCat.{v} (End X)ᵐᵒᵖ) AddCommGrpCat.{v} ≅
      ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop :=
  sourceEndRightDerivedForgetIso X n ≪≫ (preadditiveCoyoneda.obj (op X)).rightDerivedOpIso n

/-- **Actual source-module, op and Ext compatibility triangle.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe, $X\in C$ and
$n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$,
$P_X=\mathrm{preadditiveCoyonedaObj}(X)$ and
$U:\operatorname{ModuleCat}(R_X)\to\operatorname{Ab}$ for the native exact forgetful functor.
Assume also native projective resolutions in $C^{\mathrm{op}}$.

 For
$C,X,n$ above, the actual native source-module reader followed by the existing
op Ext reader equals the original source-module right-derived Ext reader.
Every side is constructed from existing canonical comparisons.

Source: derived here. -/
theorem sourceEndRightDerivedOpIso_triangle (X : C) (n : ℕ) :
    sourceEndRightDerivedOpIso X n ≪≫ opDerivedCoyonedaIsoExtFunctorObj X n =
      sourceEndRightDerivedIsoExt X n := by
  apply Iso.ext
  apply NatTrans.ext'
  funext Y
  change ((sourceEndRightDerivedForgetIso X n).hom.app Y ≫
      ((preadditiveCoyoneda.obj (op X)).rightDerivedOpIso n).hom.app Y) ≫
      (((preadditiveCoyoneda.obj (op X)).rightDerivedOpIso n).inv.app Y ≫
        (rightDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y) =
    (sourceEndRightDerivedForgetIso X n).hom.app Y ≫
      (rightDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

end CategoryTheory.Abelian
