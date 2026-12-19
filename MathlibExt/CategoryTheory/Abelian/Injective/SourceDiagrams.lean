/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.FinitePaths
public import MathlibExt.CategoryTheory.Abelian.Injective.NativeRightDerivedModels

/-!
# **Source diagrams of injective models**

A diagram $A:J\to C$ is mapped by the selected-family functor. A source
transformation $A\to B$ has a chosen descent on each component; its
original naturality squares give cochain homotopies. The homotopy-category,
cohomology and ordinary right-derived diagrams retain these source maps,
family comparisons and coefficient transformations.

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

universe u v uD vD uJ vJ

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type uJ} [Category.{vJ} J]
variable (P Q : ∀ X : C, InjectiveResolution X)

/-- **Source diagram models.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$A\mapsto\mathcal M_P\circ A$.

Source: derived here. -/
def sourceDiagramModels (A : J ⥤ C) : J ⥤ HomotopyCategory C (ComplexShape.up ℕ) :=
  A ⋙ models P

/-- **Source diagram map.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$\sigma\mapsto\mathcal M_P(\sigma)$.

Source: derived here. -/
def sourceDiagramMap {A B : J ⥤ C} (σ : A ⟶ B) :
    sourceDiagramModels P A ⟶ sourceDiagramModels P B :=
  Functor.whiskerRight σ (models P)

/-- **Source diagram component augmentation.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$m_P(\sigma_j)\iota_{A_j}=\iota_{B_j}s(\sigma_j)$.

Source: derived here. -/
@[reassoc]
theorem sourceDiagram_component_augmentation {A B : J ⥤ C} (σ : A ⟶ B) (j : J) :
    (P (A.obj j)).ι ≫ cochainMap P (σ.app j) =
      (CochainComplex.single₀ C).map (σ.app j) ≫ (P (B.obj j)).ι :=
  cochainMap_augmentation P (σ.app j)

@[simp]
theorem sourceDiagramMap_app {A B : J ⥤ C} (σ : A ⟶ B) (j : J) :
    (sourceDiagramMap P σ).app j =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P (σ.app j)) := rfl

/-- **Source diagram cochain homotopy.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$m_P(\sigma_j)m_P(Af)\simeq m_P(Bf)m_P(\sigma_i)$.

Source: derived here. -/
def sourceDiagramCochainHomotopy {A B : J ⥤ C} (σ : A ⟶ B) {i j : J} (f : i ⟶ j) :
    Homotopy (cochainMap P (A.map f) ≫ cochainMap P (σ.app j))
      (cochainMap P (σ.app i) ≫ cochainMap P (B.map f)) :=
  sourceSquareHomotopy P (A.map f) (σ.app i) (σ.app j) (B.map f) (σ.naturality f)

/-- **Source diagram comparison.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$\mathcal M_P\circ A\cong\mathcal M_Q\circ A$.

Source: derived here. -/
def sourceDiagramComparison (A : J ⥤ C) :
    sourceDiagramModels P A ≅ sourceDiagramModels Q A :=
  Functor.isoWhiskerLeft A (comparison P Q)

/-- **Source diagram comparison naturality.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$\theta_B\mathcal M_P(\sigma)=\mathcal M_Q(\sigma)\theta_A$.

Source: derived here. -/
theorem sourceDiagramComparison_naturality {A B : J ⥤ C} (σ : A ⟶ B) :
    sourceDiagramMap P σ ≫ (sourceDiagramComparison P Q B).hom =
      (sourceDiagramComparison P Q A).hom ≫ sourceDiagramMap Q σ := by
  apply NatTrans.ext
  intro j
  exact (comparison P Q).hom.naturality (σ.app j)

/-- **Source diagram iso.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$. Take an actual source-diagram isomorphism
$A\cong B$.

$A\cong B\Longrightarrow\mathcal M_P\circ A\cong\mathcal M_P\circ B$.

Source: derived here. -/
def sourceDiagramIso {A B : J ⥤ C} (e : A ≅ B) :
    sourceDiagramModels P A ≅ sourceDiagramModels P B :=
  Functor.isoWhiskerRight e (models P)

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **Source diagram cohomology.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$A\mapsto\mathcal H_{P,F}^n\circ A$.

Source: derived here. -/
def sourceDiagramCohomology (A : J ⥤ C) (n : ℕ) : J ⥤ D :=
  A ⋙ cohomologyModels P F n

/-- **Source diagram cohomology map.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$\sigma\mapsto\mathcal H_{P,F}^n(\sigma)$.

Source: derived here. -/
def sourceDiagramCohomologyMap {A B : J ⥤ C} (σ : A ⟶ B) (n : ℕ) :
    sourceDiagramCohomology P F A n ⟶ sourceDiagramCohomology P F B n :=
  Functor.whiskerRight σ (cohomologyModels P F n)

/-- **Source diagram cohomology naturality.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$\mathcal H^n(\sigma_j)\mathcal H^n(Af)=\mathcal H^n(Bf)\mathcal H^n(\sigma_i)$.

Source: derived here. -/
@[reassoc]
theorem sourceDiagramCohomology_naturality {A B : J ⥤ C} (σ : A ⟶ B)
    {i j : J} (f : i ⟶ j) (n : ℕ) :
    (cohomologyModels P F n).map (A.map f) ≫ (cohomologyModels P F n).map (σ.app j) =
      (cohomologyModels P F n).map (σ.app i) ≫ (cohomologyModels P F n).map (B.map f) :=
  cohomology_sourceSquare P F (A.map f) (σ.app i) (σ.app j) (B.map f) (σ.naturality f) n

/-- **Source diagram coefficient.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$.

$H^n(\tau_{B_j})\mathcal H_{P,F}^n(\sigma_j)=\mathcal H_{P,G}^n(\sigma_j)H^n(\tau_{A_j})$.

Source: derived here. -/
@[reassoc]
theorem sourceDiagram_coefficient {G : C ⥤ D} [G.Additive] {A B : J ⥤ C}
    (σ : A ⟶ B) (τ : F ⟶ G) (n : ℕ) (j : J) :
    (cohomologyModels P F n).map (σ.app j) ≫
        (cohomologyCoefficientMap P τ n).app (B.obj j) =
      (cohomologyCoefficientMap P τ n).app (A.obj j) ≫
        (cohomologyModels P G n).map (σ.app j) :=
  (cohomologyCoefficientMap P τ n).naturality (σ.app j)

variable [HasInjectiveResolutions C]

/-- **Source diagram iso.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$. Assume injective resolutions are available in
$C$ and use the ordinary right-derived functor.

$R^nF\circ A\cong\mathcal H_{P,F}^n\circ A$.

Source: derived here. -/
def nativeSourceDiagramIso (A : J ⥤ C) (n : ℕ) :
    A ⋙ F.rightDerived n ≅ sourceDiagramCohomology P F A n :=
  Functor.isoWhiskerLeft A (nativeDerivedIso P F n)

/-- **Source diagram iso naturality.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Take $A,B:J\to C$,
$\sigma:A\to B$, $\tau:F\to G$ and $n\in\mathbb N$. Assume injective resolutions are available in
$C$ and use the ordinary right-derived functor.

$c_B^nR^nF(\sigma)=\mathcal H_{P,F}^n(\sigma)c_A^n$.

Source: derived here. -/
theorem nativeSourceDiagramIso_naturality {A B : J ⥤ C} (σ : A ⟶ B) (n : ℕ) :
    Functor.whiskerRight σ (F.rightDerived n) ≫ (nativeSourceDiagramIso P F B n).hom =
      (nativeSourceDiagramIso P F A n).hom ≫ sourceDiagramCohomologyMap P F σ n := by
  apply NatTrans.ext
  intro j
  exact (nativeDerivedIso P F n).hom.naturality (σ.app j)

end CategoryTheory.InjectiveResolution.Selected
