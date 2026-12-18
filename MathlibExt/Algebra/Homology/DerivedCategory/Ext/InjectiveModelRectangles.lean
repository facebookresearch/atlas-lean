/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelComposableTransport
public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelTargetMorphism

/-!
# Actual three-model source and target coefficient rectangles

A cocycle is precomposed by its source coefficient and postcomposed by an actual
target-model map. The two operations commute as literal cocycle operations. The
native Ext reader consequently gives the diagram-order coefficient rectangle.
This is retained by actual augmentation-compatible exact-functor model maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasDerivedCategory.{t} C] {X X' Y Y' Y'' : C} {n : ℕ}

/-- **Original source and target model maps commute on their native cocycle.**
Fix abelian $C$ with Hom world $v$, objects $X',X,Y,Y'\in C$, $n\in\mathbb N$,
actual injective resolutions $I,J$ of $Y,Y'$, a source morphism $a:X'\to X$,
$v:I\to J$, and $z\in Z^n\operatorname{Hom}(X[0],I)$. Then
$(a[0]^*z);v=a[0]^*(z;v)$ as native cocycles.

Source: derived here. -/
lemma injectiveModelCocycle_pre_post (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (a : X' ⟶ X)
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (z.precomp ((CochainComplex.singleFunctor C 0).map a)).postcomp v =
      (z.postcomp v).precomp ((CochainComplex.singleFunctor C 0).map a) := by
  apply Cocycle.equivHomShift.symm.injective
  simp only [Cocycle.equivHomShift_symm_postcomp,
    Cocycle.equivHomShift_symm_precomp, Category.assoc]

/-- **The original reader gives a source-target Ext coefficient rectangle.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, objects
$X',X,Y,Y'\in C$, $n\in\mathbb N$, actual resolutions $I,J$, morphisms
$a:X'\to X$, $b:Y\to Y'$ and $v:I\to J$ satisfying
$\iota_I;v=b[0];\iota_J$. For $z\in Z^n\operatorname{Hom}(X[0],I)$,
$\mu_J[(a[0]^*z);v]=\operatorname{Ext}^0(a);\mu_I[z];\operatorname{Ext}^0(b)$,
with the displayed degree-zero compositions in diagram order.

Source: derived here. -/
lemma injectiveReader_source_target_rectangle (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (a : X' ⟶ X) (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (hv : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm
        (.mk ((z.precomp ((CochainComplex.singleFunctor C 0).map a)).postcomp v)) =
      ((Ext.mk₀ a).comp (I.extEquivCohomologyClass.symm (.mk z)) (zero_add n)).comp
        (Ext.mk₀ b) (add_zero n) := by
  rw [injectiveReader_target_postcomp I J b v hv, injectiveReader_source_precomp]

/-- **Three original model augmentations compose along the literal target coefficient.**
Fix abelian $C$, actual injective resolutions $I,J,L$ of $Y,Y',Y''$, morphisms
$b:Y\to Y'$, $c:Y'\to Y''$, and actual model maps $v:I\to J$, $w:J\to L$.
If $\iota_I;v=b[0];\iota_J$ and $\iota_J;w=c[0];\iota_L$, then
$\iota_I;(v;w)=(b;c)[0];\iota_L$ with the original single-complex functor.

Source: derived here. -/
lemma injectiveModel_target_augmentation_comp (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (L : InjectiveResolution Y'')
    (b : Y ⟶ Y') (c : Y' ⟶ Y'')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ L.cochainComplex)
    (hv : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (hw : J.ι' ≫ w = (CochainComplex.singleFunctor C 0).map c ≫ L.ι') :
    I.ι' ≫ (v ≫ w) = (CochainComplex.singleFunctor C 0).map (b ≫ c) ≫ L.ι' := by
  rw [← Category.assoc, hv, Category.assoc, hw, Functor.map_comp]
  simp only [Category.assoc]

/-- **Three-model postcomposition reads as iterated original target coefficients.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, actual resolutions
$I,J,L$ of $Y,Y',Y''$, $X\in C$, $n\in\mathbb N$, target morphisms $b,c$, and
actual maps $v,w$ with their literal augmentation squares. For a native cocycle
$z\in Z^n\operatorname{Hom}(X[0],I)$,
$\mu_L[(z;v);w]=(\mu_I[z];\operatorname{Ext}^0b);\operatorname{Ext}^0c$.

Source: derived here. -/
lemma injectiveReader_three_model_target_comp (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (L : InjectiveResolution Y'')
    (b : Y ⟶ Y') (c : Y' ⟶ Y'')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ L.cochainComplex)
    (hv : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (hw : J.ι' ≫ w = (CochainComplex.singleFunctor C 0).map c ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm (.mk ((z.postcomp v).postcomp w)) =
      ((I.extEquivCohomologyClass.symm (.mk z)).comp (Ext.mk₀ b) (add_zero n)).comp
        (Ext.mk₀ c) (add_zero n) := by
  rw [injectiveReader_target_postcomp J L c w hw,
    injectiveReader_target_postcomp I J b v hv]

/-- **The actual three-model rectangle is also the direct composite target action.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, actual resolutions
$I,J,L$, coefficients $b:Y\to Y'$, $c:Y'\to Y''$, maps $v,w$ with literal
augmentation compatibility, and $z\in Z^n\operatorname{Hom}(X[0],I)$.
Then $\mu_L[(z;v);w]=\mu_I[z];\operatorname{Ext}^0(b;c)$.

Source: derived here. -/
lemma injectiveReader_three_model_target_direct (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (L : InjectiveResolution Y'')
    (b : Y ⟶ Y') (c : Y' ⟶ Y'')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ L.cochainComplex)
    (hv : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (hw : J.ι' ≫ w = (CochainComplex.singleFunctor C 0).map c ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm (.mk ((z.postcomp v).postcomp w)) =
      (I.extEquivCohomologyClass.symm (.mk z)).comp (Ext.mk₀ (b ≫ c)) (add_zero n) := by
  rw [injectiveReader_three_model_target_comp I J L b c v w hv hw]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

universe uD vD wD tD

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]

/-- **An exact-functor model retains the full source-target coefficient rectangle.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $X',X,Y,Y'\in C$, $a:X'\to X$, $b:Y\to Y'$ and $n\in\mathbb N$.
Let $I$ resolve $Y$, $J$ resolve $\Phi Y$, and $L$ resolve $\Phi Y'$. Actual maps
$u:\Phi_{\mathrm{HC}}I\to J$, $v:J\to L$ satisfy their literal augmentations.
For a native cocycle $z$, let $z_{\Phi,u}=(\chi_X^{-1})^*(\Phi_*z);u$.
Then $\mu_L[(\Phi(a)[0]^*z_{\Phi,u});v]
=\operatorname{Ext}^0(\Phi a);\operatorname{Ext}(\Phi)(\mu_I[z]);
\operatorname{Ext}^0(\Phi b)$.

Source: derived here. -/
lemma exactFunctorModel_source_target_rectangle (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Φ.obj Y')) (a : X' ⟶ X) (b : Y ⟶ Y')
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : J.cochainComplex ⟶ L.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : J.ι' ≫ v = (CochainComplex.singleFunctor D 0).map (Φ.map b) ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm
        (.mk (((exactFunctorModelCocycle Φ I J u z).precomp
          ((CochainComplex.singleFunctor D 0).map (Φ.map a))).postcomp v)) =
      ((Ext.mk₀ (Φ.map a)).comp
        ((I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ) (zero_add n)).comp
          (Ext.mk₀ (Φ.map b)) (add_zero n) := by
  rw [injectiveReader_source_target_rectangle J L (Φ.map a) (Φ.map b) v hv]
  rw [← extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu z]

end CategoryTheory.InjectiveResolution
