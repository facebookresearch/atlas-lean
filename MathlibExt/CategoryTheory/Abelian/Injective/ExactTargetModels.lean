/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CohomologyModels
public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso

/-!
# **Exact target coefficients on actual selected injective models**

Let $C,D,A$ be abelian, $P,Q$ actual injective resolution families in $C$, and
$F,G:C\to D$ additive. For additive $E:D\to A$ preserving homology, the native
homology comparison on the original mapped cocomplex gives
$t_{P,F,E}^n:\mathcal H_{P,F E}^n\cong\mathcal H_{P,F}^n E$. Here
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$; all source maps are the actual selected descents.

These charts retain source maps, actual augmented representatives, coefficient
transformations $\alpha:F\to G$ and the original identity-base family comparisons.
The construction reuses the native short-complex homology comparison; it neither
chooses a new resolution nor assumes an output chart or compatibility square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uA vA

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive] (E : D ⥤ A) [E.Additive] [E.PreservesHomology]

/-- **Actual selected-model target chart.** For the abelian categories
$C,D,A$ above, the original $P_X$ and additive $F,E$ give
$H^n(EFP_X)\cong E(H^n(FP_X))$ by native preservation of homology.

Source: derived here. -/
def exactTargetComponent (n : ℕ) (X : C) :
    (cohomologyModels P (F ⋙ E) n).obj X ≅ E.obj ((cohomologyModels P F n).obj X) :=
  (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex).sc n).mapHomologyIso E

/-- **Original target-chart source square.** For the same $C,D,A,P,F,E$,
$f:X\to Y$ retains the actual mapped selected descent through the two target
homology charts, without an expected mapping premise.

Source: derived here. -/
@[reassoc]
theorem exactTargetComponent_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (cohomologyModels P (F ⋙ E) n).map f ≫ (exactTargetComponent P F E n Y).hom =
      (exactTargetComponent P F E n X).hom ≫ E.map ((cohomologyModels P F n).map f) :=
  E.mapHomologicalComplexHomologyIso_hom_naturality (ComplexShape.up ℕ) n
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f))

/-- **Whole exact target chart of selected models.** The actual native
components form $t_{P,F,E}^n:\mathcal H_{P,F E}^n\cong\mathcal H_{P,F}^n E$,
retaining the original family $P$ and every source morphism.

Source: derived here. -/
def exactTargetIso (n : ℕ) : cohomologyModels P (F ⋙ E) n ≅ cohomologyModels P F n ⋙ E :=
  NatIso.ofComponents (exactTargetComponent P F E n) (by
    intro X Y f
    exact exactTargetComponent_naturality P F E n f)

/-- **Actual augmented map through the exact target chart.** If
$\phi:P_X\to P_Y$ is an actual augmented map over $f:X\to Y$, the source square
also holds with the original homology maps of $F\phi$ and $EF\phi$.

Source: derived here. -/
@[reassoc]
theorem exactTargetIso_of_augmented (n : ℕ) {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    HomologicalComplex.homologyMap
        (((F ⋙ E).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n ≫
        (exactTargetIso P F E n).hom.app Y =
      (exactTargetIso P F E n).hom.app X ≫ E.map
        (HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n) :=
  E.mapHomologicalComplexHomologyIso_hom_naturality (ComplexShape.up ℕ) n
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)

variable {F} {G : C ⥤ D} [G.Additive]

/-- **Original coefficient square through exact target transport.** For
$\alpha:F\to G$, the actual model coefficient maps retain the native chart
$t_{P,F,E}^n$, with target coefficient $E\alpha$ and no supplied square.

Source: derived here. -/
theorem exactTargetIso_coefficient (α : F ⟶ G) (n : ℕ) :
    cohomologyCoefficientMap P (Functor.whiskerRight α E) n ≫ (exactTargetIso P G E n).hom =
      (exactTargetIso P F E n).hom ≫ Functor.whiskerRight (cohomologyCoefficientMap P α n) E := by
  apply NatTrans.ext'
  funext X
  exact E.mapHomologicalComplexHomologyIso_hom_naturality (ComplexShape.up ℕ) n
    ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex)

/-- **Original family comparison through exact target transport.** The
identity-base comparison of actual families $P,Q$ retains both native target
charts and the original homology comparison under $E$.

Source: derived here. -/
theorem exactTargetIso_comparison (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (cohomologyComparison P Q (F ⋙ E) n).hom ≫ (exactTargetIso Q F E n).hom =
      (exactTargetIso P F E n).hom ≫ Functor.whiskerRight (cohomologyComparison P Q F n).hom E := by
  apply NatTrans.ext'
  funext X
  exact E.mapHomologicalComplexHomologyIso_hom_naturality (ComplexShape.up ℕ) n
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X)))

end CategoryTheory.InjectiveResolution.Selected
