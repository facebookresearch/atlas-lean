/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CohomologyModels
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# **Right-derived functors and injective model comparisons**

The computation charts $R^nF(X)\cong H^n(FP_X)$ assemble into an
isomorphism of functors. They retain the original source maps and
coefficient transformations. For two chosen families, the comparison
triangle identifies their computation charts with the same ordinary
right-derived functor.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]

/-- **Homotopy iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$RF_{\mathrm h}\cong\mathcal M_{P,F}$.

Source: derived here. -/
def nativeHomotopyIso : F.rightDerivedToHomotopyCategory ≅ coefficientModels P F :=
  NatIso.ofComponents (fun X => (P X).isoRightDerivedToHomotopyCategoryObj F) (by
    intro X Y f
    exact InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality f
      (P X) (P Y) (cochainMap P f) (cochainMap_zero_augmentation P f) F)

@[simp]
theorem nativeHomotopyIso_app (X : C) :
    (nativeHomotopyIso P F).app X = (P X).isoRightDerivedToHomotopyCategoryObj F := rfl

/-- **Derived iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$c_{P,F}^n:R^nF\cong\mathcal H_{P,F}^n$.

Source: derived here. -/
def nativeDerivedIso (n : ℕ) : F.rightDerived n ≅ cohomologyModels P F n :=
  NatIso.ofComponents (fun X => (P X).isoRightDerivedObj F n) (by
    intro X Y f
    exact InjectiveResolution.isoRightDerivedObj_hom_naturality f (P X) (P Y)
      (cochainMap P f) (cochainMap_zero_augmentation P f) F n)

@[simp]
theorem nativeDerivedIso_app (n : ℕ) (X : C) :
    (nativeDerivedIso P F n).app X = (P X).isoRightDerivedObj F n := rfl

/-- **Derived iso naturality.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$c_Y^n R^nF(f)=H^n(Fm_P(f))c_X^n$.

Source: derived here. -/
@[reassoc]
theorem nativeDerivedIso_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (F.rightDerived n).map f ≫ (nativeDerivedIso P F n).hom.app Y =
      (nativeDerivedIso P F n).hom.app X ≫ (cohomologyModels P F n).map f :=
  (nativeDerivedIso P F n).hom.naturality f

/-- **Right derived map of augmented.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$. The map $\phi:P_X\to P_Y$ is augmented over $f:X\to Y$, so
$\phi\iota_X=\iota_Ys(f)$.

$R^nF(f)=(c_Y^n)^{-1}H^n(F\phi)c_X^n$.

Source: derived here. -/
theorem rightDerived_map_of_augmented (n : ℕ) {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    (F.rightDerived n).map f = (nativeDerivedIso P F n).hom.app X ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n ≫
      (nativeDerivedIso P F n).inv.app Y :=
  Functor.rightDerived_map_eq F n f φ.hom φ.ι_comp_hom

/-- **Derived iso comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$\theta_{P,Q,F}^n c_{P,F}^n=c_{Q,F}^n$.

Source: derived here. -/
theorem nativeDerivedIso_comparison (n : ℕ) :
    (nativeDerivedIso P F n).hom ≫ (cohomologyComparison P Q F n).hom =
      (nativeDerivedIso Q F n).hom := by
  apply NatTrans.ext
  intro X
  change ((P X).isoRightDerivedObj F n).hom ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) n =
    ((Q X).isoRightDerivedObj F n).hom
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X) (P X) (Q X)
    (InjectiveResolution.desc (𝟙 X) (Q X) (P X))
    (InjectiveResolution.desc_commutes_zero (𝟙 X) (Q X) (P X)) F n
  simpa only [Functor.map_id, Category.id_comp] using h.symm

/-- **Cohomology comparison eq native.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$\theta_{P,Q,F}^n=c_{Q,F}^n(c_{P,F}^n)^{-1}$.

Source: derived here. -/
theorem cohomologyComparison_eq_native (n : ℕ) :
    cohomologyComparison P Q F n =
      (nativeDerivedIso P F n).symm ≪≫ nativeDerivedIso Q F n := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  apply (cancel_epi ((nativeDerivedIso P F n).hom.app X)).1
  change (nativeDerivedIso P F n).hom.app X ≫ (cohomologyComparison P Q F n).hom.app X =
    (nativeDerivedIso P F n).hom.app X ≫
      ((nativeDerivedIso P F n).inv.app X ≫ (nativeDerivedIso Q F n).hom.app X)
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact congrArg (fun τ => τ.app X) (nativeDerivedIso_comparison P Q F n)

/-- **Homotopy iso comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$\theta_{P,Q,F}c_{P,F}^{\mathrm h}=c_{Q,F}^{\mathrm h}$.

Source: derived here. -/
theorem nativeHomotopyIso_comparison :
    (nativeHomotopyIso P F).hom ≫ (coefficientComparison P Q F).hom =
      (nativeHomotopyIso Q F).hom := by
  apply NatTrans.ext
  intro X
  change ((P X).isoRightDerivedToHomotopyCategoryObj F).hom ≫
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) =
    ((Q X).isoRightDerivedToHomotopyCategoryObj F).hom
  have h := InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality
    (𝟙 X) (P X) (Q X) (InjectiveResolution.desc (𝟙 X) (Q X) (P X))
    (InjectiveResolution.desc_commutes_zero (𝟙 X) (Q X) (P X)) F
  simpa only [Functor.map_id, Category.id_comp] using h.symm

variable {F} {G : C ⥤ D} [G.Additive]

/-- **Derived iso coefficient app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$c_{P,G,X}^n(R^n\tau)_X=H^n(\tau(P_X))c_{P,F,X}^n$.

Source: derived here. -/
@[reassoc]
theorem nativeDerivedIso_coefficient_app (τ : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived τ n).app X ≫ (nativeDerivedIso P G n).hom.app X =
      (nativeDerivedIso P F n).hom.app X ≫ (cohomologyCoefficientMap P τ n).app X := by
  change (NatTrans.rightDerived τ n).app X ≫ ((P X).isoRightDerivedObj G n).hom =
    ((P X).isoRightDerivedObj F n).hom ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n
  rw [InjectiveResolution.rightDerived_app_eq τ (P X) n, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Derived iso coefficient.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families, $F,G:C\to D$ additive
and $n\in\mathbb N$.

$c_{P,G}^nR^n\tau=H^n(\tau_P)c_{P,F}^n$.

Source: derived here. -/
theorem nativeDerivedIso_coefficient (τ : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived τ n ≫ (nativeDerivedIso P G n).hom =
      (nativeDerivedIso P F n).hom ≫ cohomologyCoefficientMap P τ n := by
  apply NatTrans.ext
  intro X
  exact nativeDerivedIso_coefficient_app P τ n X

end CategoryTheory.InjectiveResolution.Selected
