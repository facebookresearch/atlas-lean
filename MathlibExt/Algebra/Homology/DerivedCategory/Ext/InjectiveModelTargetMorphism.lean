/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelCoefficientCoherence

/-!
# Target morphisms in actual injective-resolution Ext readers

An actual chain map between injective resolutions need only respect the original
augmentations along a given target morphism. Its postcomposition on the original
cocycle reads as native Ext composition with that target morphism in degree zero.
The proof uses the original augmentation inverse and the literal chain-map square.
No chosen-model equivalence or desired Ext comparison is required as input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasDerivedCategory.{t} C] {X Y Y' : C} {n : ℕ}

/-- **An actual augmentation square transports the inverse roof along its target morphism.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom and derived worlds $v,t$, objects
$Y,Y'\in C$, actual injective resolutions $I,J$, a morphism $b:Y\to Y'$ and
$v:I\to J$ with $\iota_I;v=b[0];\iota_J$. In the native derived localization,
$Qv;(Q\iota_J)^{-1}=(Q\iota_I)^{-1};Q(b[0])$.

Source: derived here. -/
lemma targetMorphism_inverse_augmentation (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (h : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι') :
    DerivedCategory.Q.map v ≫ inv (DerivedCategory.Q.map J.ι') =
      inv (DerivedCategory.Q.map I.ι') ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b) := by
  apply (cancel_epi (DerivedCategory.Q.map I.ι')).1
  calc
    DerivedCategory.Q.map I.ι' ≫
        (DerivedCategory.Q.map v ≫ inv (DerivedCategory.Q.map J.ι')) =
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b) := by
          rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
            IsIso.hom_inv_id, Category.comp_id]
    _ = DerivedCategory.Q.map I.ι' ≫
        (inv (DerivedCategory.Q.map I.ι') ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b)) := by
          rw [IsIso.hom_inv_id_assoc]

/-- **An original cocycle postcomposed by an actual model map reads as target Ext composition.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, $X,Y,Y'\in C$,
$n\in\mathbb N$, actual resolutions $I,J$ of $Y,Y'$, a morphism $b:Y\to Y'$ and
$v:I\to J$ with $\iota_I;v=b[0];\iota_J$. For
$z\in Z^n\operatorname{Hom}(X[0],I)$, the native inverse Ext readers satisfy
$\mu_J[z;v]=\mu_I[z];\operatorname{Ext}^0(b)$.

Source: derived here. -/
lemma injectiveReader_target_postcomp (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (h : I.ι' ≫ v = (CochainComplex.singleFunctor C 0).map b ≫ J.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (.mk (z.postcomp v)) =
      (I.extEquivCohomologyClass.symm (.mk z)).comp (Ext.mk₀ b) (add_zero n) := by
  apply Ext.ext
  simp only [I.extEquivCohomologyClass_symm_mk_hom,
    J.extEquivCohomologyClass_symm_mk_hom, Cocycle.equivHomShift_symm_postcomp,
    Ext.comp_hom, Ext.mk₀_hom, DerivedCategory.singleFunctorIsoCompQ,
    Iso.refl_hom, NatTrans.id_app, Iso.refl_inv, Category.comp_id,
    ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀, ShiftedHom.map,
    Functor.map_comp, Category.assoc]
  rw [DerivedCategory.Q.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp, targetMorphism_inverse_augmentation I J b v h,
    Functor.map_comp]

/-- **Homotopic augmentation compatibility gives the same target-morphism inverse roof.**
Fix abelian $C$ with Hom and derived worlds, $Y,Y'\in C$, actual injective
resolutions $I,J$, a morphism $b:Y\to Y'$ and $v:I\to J$. Give a native homotopy
$\iota_I;v\simeq b[0];\iota_J$. Then
$Qv;(Q\iota_J)^{-1}=(Q\iota_I)^{-1};Q(b[0])$.

Source: derived here. -/
lemma targetMorphism_inverse_augmentation_of_homotopy (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (h : Homotopy (I.ι' ≫ v) ((CochainComplex.singleFunctor C 0).map b ≫ J.ι')) :
    DerivedCategory.Q.map v ≫ inv (DerivedCategory.Q.map J.ι') =
      inv (DerivedCategory.Q.map I.ι') ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b) := by
  have hQ := DerivedCategory.Q_map_eq_of_homotopy h
  simp only [Functor.map_comp] at hQ
  apply (cancel_epi (DerivedCategory.Q.map I.ι')).1
  calc
    DerivedCategory.Q.map I.ι' ≫
        (DerivedCategory.Q.map v ≫ inv (DerivedCategory.Q.map J.ι')) =
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b) := by
          rw [← Category.assoc, hQ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    _ = DerivedCategory.Q.map I.ι' ≫
        (inv (DerivedCategory.Q.map I.ι') ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map b)) := by
          rw [IsIso.hom_inv_id_assoc]

/-- **A target-morphism model map with a homotopic augmentation square has native Ext readout.**
Fix abelian $C$ with independent Hom, Ext and derived worlds, $X,Y,Y'\in C$,
$n\in\mathbb N$, actual resolutions $I,J$, $b:Y\to Y'$ and $v:I\to J$.
For a native homotopy $\iota_I;v\simeq b[0];\iota_J$ and native cocycle
$z\in Z^n\operatorname{Hom}(X[0],I)$, the same original readers satisfy
$\mu_J[z;v]=\mu_I[z];\operatorname{Ext}^0(b)$.

Source: derived here. -/
lemma injectiveReader_target_postcomp_of_homotopy (I : InjectiveResolution Y)
    (J : InjectiveResolution Y') (b : Y ⟶ Y')
    (v : I.cochainComplex ⟶ J.cochainComplex)
    (h : Homotopy (I.ι' ≫ v) ((CochainComplex.singleFunctor C 0).map b ≫ J.ι'))
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (.mk (z.postcomp v)) =
      (I.extEquivCohomologyClass.symm (.mk z)).comp (Ext.mk₀ b) (add_zero n) := by
  apply Ext.ext
  simp only [I.extEquivCohomologyClass_symm_mk_hom,
    J.extEquivCohomologyClass_symm_mk_hom, Cocycle.equivHomShift_symm_postcomp,
    Ext.comp_hom, Ext.mk₀_hom, DerivedCategory.singleFunctorIsoCompQ,
    Iso.refl_hom, NatTrans.id_app, Iso.refl_inv, Category.comp_id,
    ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀, ShiftedHom.map,
    Functor.map_comp, Category.assoc]
  rw [DerivedCategory.Q.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp, targetMorphism_inverse_augmentation_of_homotopy I J b v h,
    Functor.map_comp]

universe uD vD wD tD

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]

/-- **The mapped actual model is natural along a target morphism and its literal model map.**
Fix abelian $C,D$ with independent worlds, exact additive $\Phi:C\to D$,
$X,Y,Y'\in C$ and $n\in\mathbb N$. Let $I$ resolve $Y$, $J$ resolve $\Phi Y$,
and $L$ resolve $\Phi Y'$. Let $u:\Phi_{\mathrm{HC}}I\to J$ satisfy its actual
augmentation equation, and let $v:J\to L$ satisfy
$\iota_J;v=(\Phi b)[0];\iota_L$ for $b:Y\to Y'$.
For a native cocycle $z$, the original readout is
$\mu_L[z_{\Phi,u};v]=\operatorname{Ext}(\Phi)(\mu_I[z]);\operatorname{Ext}^0(\Phi b)$.

Source: derived here. -/
lemma exactFunctorModelCocycle_target_postcomp_readout (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Φ.obj Y')) (b : Y ⟶ Y')
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : J.cochainComplex ⟶ L.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : J.ι' ≫ v = (CochainComplex.singleFunctor D 0).map (Φ.map b) ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm (.mk ((exactFunctorModelCocycle Φ I J u z).postcomp v)) =
      ((I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ).comp
        (Ext.mk₀ (Φ.map b)) (add_zero n) := by
  rw [injectiveReader_target_postcomp J L (Φ.map b) v hv]
  rw [← extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu z]

end CategoryTheory.InjectiveResolution
