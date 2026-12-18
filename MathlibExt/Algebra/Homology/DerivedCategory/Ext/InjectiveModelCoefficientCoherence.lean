/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelExactFunctorNormalization

/-!
# Coefficient coherence for actual mapped injective-model cocycles

The cocycle here is the native mapped cochain, precomposed by the original
single-complex comparison and postcomposed by a supplied augmentation-compatible
resolution map. Its readout is independent of the chosen target injective model.
An arbitrary natural transformation between exact functors gives a square between
these actual cocycle readouts, with no invertibility requirement on the coefficient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe uC vC wC tC uD vD wD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasExt.{wC} C] [HasExt.{wD} D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  {X Y : C} {n : ℕ}

/-- **The actual cocycle transported to a supplied target injective model.**
Fix abelian $C,D$ with Hom worlds $v_C,v_D$ and additive $\Phi:C\to D$. For
$X,Y\in C$, $n\in\mathbb N$, actual resolutions $I$ of $Y$ and $J$ of $\Phi Y$,
$u:\Phi_{\mathrm{HC}}I\to J$, and $z\in Z^n\operatorname{Hom}(X[0],I)$, define
$z_{\Phi,u}=(\chi_X^{-1})^*(\Phi_*z);u$. Here $\chi_X$ is the native
single-complex comparison and $\Phi_*z$ is closed by native differential naturality.
This definition requires only additivity; augmentation compatibility enters its
Ext normalization theorem.

Source: derived here. -/
def exactFunctorModelCocycle (Φ : C ⥤ D) [Φ.Additive]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    Cocycle ((CochainComplex.singleFunctor D 0).obj (Φ.obj X)) J.cochainComplex (n : ℤ) :=
  ((Cocycle.mk
      ((z : Cochain ((CochainComplex.singleFunctor C 0).obj X)
        I.cochainComplex (n : ℤ)).map Φ) ((n : ℤ) + 1) rfl
      (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])).precomp
    ((Φ.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp u

/-- **Changing the actual target injective model preserves the transported Ext class.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $X,Y\in C$ and $n\in\mathbb N$. Let $I$ resolve $Y$, let $J,J'$
resolve $\Phi Y$, and let $u:\Phi_{\mathrm{HC}}I\to J$, $v:\Phi_{\mathrm{HC}}I\to J'$
satisfy $\Phi\iota_I;u=\chi_Y;\iota_J$ and
$\Phi\iota_I;v=\chi_Y;\iota_{J'}$. For a native cocycle $z$ define
$z_{\Phi,u}=(\chi_X^{-1})^*(\Phi_*z);u$ and similarly $z_{\Phi,v}$.
The original inverse Ext readers satisfy $\mu_J[z_{\Phi,u}]=\mu_{J'}[z_{\Phi,v}]$.

Source: derived here. -/
lemma exactFunctorModelCocycle_target_choice (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (I : InjectiveResolution Y) (J J' : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ v =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J'.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Φ I J u z)) =
      J'.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Φ I J' v z)) := by
  dsimp only [exactFunctorModelCocycle]
  exact (extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu z).symm.trans
    (extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J' v hv z)

/-- **A noninvertible coefficient transformation gives the actual model-reader square.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi,\Psi:C\to D$, and any $\tau:\Phi\to\Psi$. Let $I$ resolve $Y\in C$, let
$J_\Phi,J_\Psi$ resolve $\Phi Y,\Psi Y$, and let $u,v$ commute with the literal
augmentations via the native single comparisons. For $X\in C$, $n\in\mathbb N$
and $z\in Z^n\operatorname{Hom}(X[0],I)$, define
$a_\Phi=\mu_{J_\Phi}[(\chi_{\Phi,X}^{-1})^*(\Phi_*z);u]$ and similarly $a_\Psi$.
Then $a_\Phi;\operatorname{Ext}^0(\tau_Y)
=\operatorname{Ext}^0(\tau_X);a_\Psi$, with the native degree-zero composition laws.

Source: derived here. -/
lemma exactFunctorModelCocycle_coefficient_square {Φ Ψ : C ⥤ D}
    [Φ.Additive] [Ψ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (τ : Φ ⟶ Ψ)
    (I : InjectiveResolution Y) (JΦ : InjectiveResolution (Φ.obj Y))
    (JΨ : InjectiveResolution (Ψ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΦ.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ JΨ.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ JΦ.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ JΨ.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (JΦ.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Φ I JΦ u z))).comp
        (Ext.mk₀ (τ.app Y)) (add_zero n) =
      (Ext.mk₀ (τ.app X)).comp
        (JΨ.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Ψ I JΨ v z)))
          (zero_add n) := by
  dsimp only [exactFunctorModelCocycle]
  rw [← extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I JΦ u hu z,
    ← extEquivCohomologyClass_mapExactFunctor_mappedCocycle Ψ I JΨ v hv z]
  exact Ext.mapExactFunctor_comp_mk₀_natTransApp
    (I.extEquivCohomologyClass.symm (.mk z)) τ

end CategoryTheory.InjectiveResolution
