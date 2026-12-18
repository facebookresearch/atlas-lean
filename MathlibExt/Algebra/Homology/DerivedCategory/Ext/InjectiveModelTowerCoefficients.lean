/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelRectangles

/-!
# Coefficient rectangles in an actual tower of injective models

An exact-functor tower is evaluated by two actual augmentation-compatible maps of
integer complexes. The native cocycle readout agrees with the original composite
exact-functor Ext map. Source and target coefficients may then be inserted before,
between or after the two stages without changing the diagram-order Ext rectangle.
This keeps the chosen input maps and original augmentation constraints explicit.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe uC vC wC tC uD vD wD tD uE vE wE tE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  [HasDerivedCategory.{tC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  [HasDerivedCategory.{tE} E]
  {X X' Y Y' : C} {n : ℕ}
  (Φ : C ⥤ D) (Ψ : D ⥤ E) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]

/-- **A source coefficient commutes with both actual model stages in its Ext readout.**
Fix abelian $C,D,E$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $\Psi:D\to E$, $a:X'\to X$, $Y\in C$, and $n\in\mathbb N$.
Let $I,J,L$ resolve $Y,\Phi Y,\Psi\Phi Y$, and let actual maps $u,v$ commute
with their original augmentations. For a native cocycle $z$ define
$z_{\Phi,u}$ and $(z_{\Phi,u})_{\Psi,v}$ using the native single comparisons.
Then $\mu_L[((a[0]^*z)_{\Phi,u})_{\Psi,v}]
=\operatorname{Ext}^0(\Psi\Phi a);\mu_L[(z_{\Phi,u})_{\Psi,v}]$.

Source: derived here. -/
lemma injectiveModelTower_source_coefficient (a : X' ⟶ X)
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Ψ.obj (Φ.obj Y)))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ L.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app (Φ.obj Y) ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Ψ J L v
          (exactFunctorModelCocycle Φ I J u
            (z.precomp ((CochainComplex.singleFunctor C 0).map a))))) =
      (Ext.mk₀ (Ψ.map (Φ.map a))).comp
        (L.extEquivCohomologyClass.symm
          (.mk (exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z))))
        (zero_add n) := by
  rw [exactFunctorModelCocycle_source_precomp Φ,
    exactFunctorModelCocycle_source_precomp Ψ]
  exact injectiveReader_source_precomp (Ψ.map (Φ.map a)) L
    (exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z))

/-- **A final actual model map gives target-coefficient naturality for the two-stage tower.**
Fix abelian $C,D,E$ with independent worlds, exact additive $\Phi:C\to D$ and
$\Psi:D\to E$, $X,Y,Y'\in C$, $b:Y\to Y'$, and $n\in\mathbb N$.
Let $I,J,L$ resolve $Y,\Phi Y,\Psi\Phi Y$ with actual augmentation-compatible
maps $u,v$. Let $L'$ resolve $\Psi\Phi Y'$ and let $w:L\to L'$ satisfy
$\iota_L;w=(\Psi\Phi b)[0];\iota_{L'}$. For native cocycle $z$,
$\mu_{L'}[((z_{\Phi,u})_{\Psi,v});w]
=\operatorname{Ext}(\Phi;\Psi)(\mu_I[z]);\operatorname{Ext}^0(\Psi\Phi b)$.

Source: derived here. -/
lemma injectiveModelTower_target_coefficient (b : Y ⟶ Y')
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Ψ.obj (Φ.obj Y)))
    (L' : InjectiveResolution (Ψ.obj (Φ.obj Y')))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ L.cochainComplex)
    (w : L.cochainComplex ⟶ L'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app (Φ.obj Y) ≫ L.ι')
    (hw : L.ι' ≫ w =
      (CochainComplex.singleFunctor E 0).map (Ψ.map (Φ.map b)) ≫ L'.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L'.extEquivCohomologyClass.symm
        (.mk ((exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z)).postcomp w)) =
      ((I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor (Φ ⋙ Ψ)).comp
        (Ext.mk₀ (Ψ.map (Φ.map b))) (add_zero n) := by
  rw [injectiveReader_target_postcomp L L' (Ψ.map (Φ.map b)) w hw,
    exactFunctorModelCocycle_iterated_readout Φ Ψ I J L u v hu hv z]

/-- **The two-stage tower gives the full original source-target coefficient rectangle.**
Fix abelian $C,D,E$ with independent worlds, exact additive $\Phi:C\to D$ and
$\Psi:D\to E$, $a:X'\to X$, $b:Y\to Y'$ and $n\in\mathbb N$. Let actual
resolutions $I,J,L,L'$ and maps $u,v,w$ satisfy the two original tower augmentations
and the final target-morphism augmentation. For native cocycle $z$,
$\mu_{L'}[(((a[0]^*z)_{\Phi,u})_{\Psi,v});w]
=\operatorname{Ext}^0(\Psi\Phi a);\operatorname{Ext}(\Phi;\Psi)(\mu_I[z]);
\operatorname{Ext}^0(\Psi\Phi b)$, in diagram order.

Source: derived here. -/
lemma injectiveModelTower_source_target_rectangle (a : X' ⟶ X) (b : Y ⟶ Y')
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Ψ.obj (Φ.obj Y)))
    (L' : InjectiveResolution (Ψ.obj (Φ.obj Y')))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ L.cochainComplex)
    (w : L.cochainComplex ⟶ L'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app (Φ.obj Y) ≫ L.ι')
    (hw : L.ι' ≫ w =
      (CochainComplex.singleFunctor E 0).map (Ψ.map (Φ.map b)) ≫ L'.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L'.extEquivCohomologyClass.symm
        (.mk ((exactFunctorModelCocycle Ψ J L v
          (exactFunctorModelCocycle Φ I J u
            (z.precomp ((CochainComplex.singleFunctor C 0).map a)))).postcomp w)) =
      ((Ext.mk₀ (Ψ.map (Φ.map a))).comp
        ((I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor (Φ ⋙ Ψ)) (zero_add n)).comp
          (Ext.mk₀ (Ψ.map (Φ.map b))) (add_zero n) := by
  rw [injectiveReader_target_postcomp L L' (Ψ.map (Φ.map b)) w hw,
    injectiveModelTower_source_coefficient Φ Ψ a I J L u v hu hv z,
    exactFunctorModelCocycle_iterated_readout Φ Ψ I J L u v hu hv z]

end CategoryTheory.InjectiveResolution
