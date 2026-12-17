/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.OpDerivedSourceEndModule

/-!
# **The source-linear degree-zero Coyoneda chart**

Let $C$ be abelian with Ext in its hom-set universe. The intrinsic source module
on $\operatorname{Ext}^0(X,Y)$ identifies naturally with the native module
$\operatorname{Hom}_C(X,Y)$ over $(\operatorname{End}X)^{\mathrm{op}}$. This uses
the existing native `preadditiveCoyonedaObj` functor, retaining all source
actions and target maps.

If $C$ also has injective resolutions and projective resolutions in its
opposite, the actual opposite-derived source module in degree zero therefore
has a natural source-linear chart to this native Coyoneda functor. It needs no
injectivity hypothesis on the target $Y$. Write $\lambda_{X,Y}$ for the chart;
the actual derived coefficient $b_r$ reads
$\lambda_{X,Y}(b_r a)=r^{\mathrm{unop}}\,;\lambda_{X,Y}(a)$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Abelian.Ext.SourceEnd

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

/-- **Native source-linear zero-degree chart.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$.

 In the abelian category $C$
above, the native Ext-to-Hom equivalences give a natural isomorphism from the
intrinsic source-module Ext functor in degree zero to the existing native
module-valued Coyoneda functor of $X$.

Source: derived here. -/
def zeroFunctorIsoCoyoneda (X : C) : functor X 0 ≅ preadditiveCoyonedaObj X :=
  NatIso.ofComponents (fun Y => (zeroLinearEquiv X Y).toModuleIso) (by
    intro Y Y' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective X Y).surjective α
    change Ext.addEquiv₀ ((Ext.mk₀ t).comp (Ext.mk₀ f) (add_zero 0)) =
      Ext.addEquiv₀ (Ext.mk₀ t) ≫ f
    rw [Ext.mk₀_comp_mk₀]
    have h₀ {Z : C} (g : X ⟶ Z) : Ext.addEquiv₀ (Ext.mk₀ g) = g := by
      simpa only [Ext.addEquiv₀_symm_apply] using (Ext.addEquiv₀.right_inv g)
    rw [h₀, h₀])

/-- **Original zero-degree Ext value.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$.

 For $f:X\to Y$ in the same abelian
category, the actual source-linear chart sends the native class
$\operatorname{mk}_0(f)$ to the original morphism $f$.

Source: derived here. -/
@[simp]
theorem zeroFunctorIsoCoyoneda_mk₀ (X Y : C) (f : X ⟶ Y) :
    (zeroFunctorIsoCoyoneda X).hom.app Y (Ext.mk₀ f) = f := by
  change Ext.addEquiv₀ (Ext.mk₀ f) = f
  simpa only [Ext.addEquiv₀_symm_apply] using (Ext.addEquiv₀.right_inv f)

variable [HasInjectiveResolutions C] [HasProjectiveResolutions Cᵒᵖ]

/-- **Actual opposite-derived zero-degree chart.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$. Assume also native injective resolutions and projective
resolutions in $C^{\mathrm{op}}$, and put
$A_X^0=(L_0\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$.

 For the same $C$ with
native resolution availability, the actual source-module op Ext comparison
and native Ext-to-Hom chart give
$A_X^0\cong\operatorname{Hom}_C(X,-)$ as module-valued functors. No target
injectivity or expected comparison is assumed.

Source: derived here. -/
def opZeroFunctorIsoCoyoneda (X : C) : opFunctor X 0 ≅ preadditiveCoyonedaObj X :=
  opFunctorIsoExt X 0 ≪≫ zeroFunctorIsoCoyoneda X

/-- **Original value of the actual zero-degree op chart.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$. Assume also native injective resolutions and projective
resolutions in $C^{\mathrm{op}}$, and put
$A_X^0=(L_0\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$.

 For
$a\in A_X^0(Y)$, the native Coyoneda value is
$\lambda_{X,Y}(a)=\operatorname{Ext.addEquiv}_0(\Omega_{X,Y}^0(a))$.

Source: derived here. -/
theorem opZeroFunctorIsoCoyoneda_apply (X Y : C)
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y) :
    (opZeroFunctorIsoCoyoneda X).hom.app Y a = Ext.addEquiv₀ (opAddEquiv X Y 0 a) := rfl

/-- **Actual source-endomorphism value in the zero chart.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$. Assume also native injective resolutions and projective
resolutions in $C^{\mathrm{op}}$, and put
$A_X^0=(L_0\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$.

 For
$r\in(\operatorname{End}X)^{\mathrm{op}}$ and $a\in A_X^0(Y)$, the original
native derived coefficient map reads precomposition by $r^{\mathrm{unop}}$
under the earned source-linear Coyoneda chart.

Source: derived here. -/
theorem opZeroFunctorIsoCoyoneda_coefficient (X Y : C) (r : (End X)ᵐᵒᵖ)
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y) :
    (opZeroFunctorIsoCoyoneda X).hom.app Y ((opCoefficient X 0 r).app Y a) =
      r.unop.asHom ≫ (opZeroFunctorIsoCoyoneda X).hom.app Y a := by
  letI := opModule X Y 0
  rw [← opModule_smul_eq]
  exact ((opZeroFunctorIsoCoyoneda X).hom.app Y).hom.map_smul r a

/-- **Actual target value in the zero chart.**
Let $C$ be abelian with Ext in its hom-set universe, $X,Y\in C$ and
$R_X=(\operatorname{End}X)^{\mathrm{op}}$. The native module-valued Coyoneda functor is
$Y\mapsto\operatorname{Hom}_C(X,Y)$. Assume also native injective resolutions and projective
resolutions in $C^{\mathrm{op}}$, and put
$A_X^0=(L_0\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$.

 For $f:Y\to Y'$ and
$a\in A_X^0(Y)$, the earned chart retains the native target map as
$\lambda_{X,Y'}(A_X^0(f)(a))=\lambda_{X,Y}(a)\,;f$.

Source: derived here. -/
theorem opZeroFunctorIsoCoyoneda_target (X : C) {Y Y' : C} (f : Y ⟶ Y')
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y) :
    (opZeroFunctorIsoCoyoneda X).hom.app Y'
        (((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.map f a) =
      (opZeroFunctorIsoCoyoneda X).hom.app Y a ≫ f :=
  ConcreteCategory.congr_hom ((opZeroFunctorIsoCoyoneda X).hom.naturality f) a

end CategoryTheory.Abelian.Ext.SourceEnd
