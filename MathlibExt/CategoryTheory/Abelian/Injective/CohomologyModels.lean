/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CoefficientModels
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# **Cohomology of additive injective models**

The objects $H^n(FP_X)$ and the homology maps of the chosen descents form
an additive functor. Homotopies identify the maps of different augmented
descents. The resulting comparison isomorphisms are natural in both the
source object and the additive coefficient functor.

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

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]

/-- **Cohomology models.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$\mathcal H_{P,F}^n(X)=H^n(FP_X)$.

Source: derived here. -/
def cohomologyModels (n : ℕ) : C ⥤ D where
  obj X := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex).homology n
  map f := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f)) n
  map_id X := by
    have h := (F.mapHomotopy (cochainMapIdHomotopy P X)).homologyMap_eq n
    simpa only [Functor.map_id, HomologicalComplex.homologyMap_id] using! h
  map_comp f g := by
    have h := (F.mapHomotopy (cochainMapCompHomotopy P f g)).homologyMap_eq n
    simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using! h

@[simp]
theorem cohomologyModels_obj (n : ℕ) (X : C) :
    (cohomologyModels P F n).obj X =
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex).homology n := rfl

/-- **Cohomology models map.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$\mathcal H_{P,F}^n(f)=H^n(Fm_P(f))$.

Source: derived here. -/
@[simp]
theorem cohomologyModels_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (cohomologyModels P F n).map f = HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f)) n := rfl

/-- **Cohomology models map of augmented.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.
The map $\phi:P_X\to P_Y$ is augmented over $f:X\to Y$, so $\phi\iota_X=\iota_Ys(f)$.

$\mathcal H_{P,F}^n(f)=H^n(F\phi)$.

Source: derived here. -/
theorem cohomologyModels_map_of_augmented (n : ℕ) {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    (cohomologyModels P F n).map f = HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n :=
  (F.mapHomotopy (cochainMapHomotopy P f φ.hom φ.ι_comp_hom)).homologyMap_eq n

/-- **Additive cohomology model functor.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$\mathcal H_{P,F}^n(f+g)=\mathcal H_{P,F}^n(f)+\mathcal H_{P,F}^n(g)$.

Source: derived here. -/
instance (n : ℕ) : (cohomologyModels P F n).Additive where
  map_add {X Y} {f g} := by
    have h := (F.mapHomotopy (cochainMapAddHomotopy P f g)).homologyMap_eq n
    rw [Functor.map_add] at h
    exact h.trans ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map_add
      (f := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f))
      (g := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P g)))

/-- **Cohomology comparison component.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$H^n(FP_X)\cong H^n(FQ_X)$.

Source: derived here. -/
def cohomologyComparisonComponent (n : ℕ) (X : C) :
    (cohomologyModels P F n).obj X ≅ (cohomologyModels Q F n).obj X where
  hom := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.homotopyEquiv (P X) (Q X)).hom) n
  inv := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.homotopyEquiv (P X) (Q X)).inv) n
  hom_inv_id := by
    have h := (F.mapHomotopy
      (InjectiveResolution.homotopyEquiv (P X) (Q X)).homotopyHomInvId).homologyMap_eq n
    simpa only [Functor.map_comp, Functor.map_id, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] using! h
  inv_hom_id := by
    have h := (F.mapHomotopy
      (InjectiveResolution.homotopyEquiv (P X) (Q X)).homotopyInvHomId).homologyMap_eq n
    simpa only [Functor.map_comp, Functor.map_id, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] using! h

@[simp]
theorem cohomologyComparisonComponent_hom (n : ℕ) (X : C) :
    (cohomologyComparisonComponent P Q F n X).hom = HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) n := rfl

/-- **Cohomology comparison component naturality.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$\theta_Y^n H^n(Fm_P(f))=H^n(Fm_Q(f))\theta_X^n$.

Source: derived here. -/
@[reassoc]
theorem cohomologyComparisonComponent_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (cohomologyModels P F n).map f ≫ (cohomologyComparisonComponent P Q F n Y).hom =
      (cohomologyComparisonComponent P Q F n X).hom ≫ (cohomologyModels Q F n).map f := by
  have h := (F.mapHomotopy (comparisonCochainHomotopy P Q f)).homologyMap_eq n
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using! h

/-- **Cohomology comparison.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$\theta_{P,Q,F}^n:\mathcal H_{P,F}^n\cong\mathcal H_{Q,F}^n$.

Source: derived here. -/
def cohomologyComparison (n : ℕ) : cohomologyModels P F n ≅ cohomologyModels Q F n :=
  NatIso.ofComponents (cohomologyComparisonComponent P Q F n) (by
    intro X Y f
    exact cohomologyComparisonComponent_naturality P Q F n f)

variable {F} {G H : C ⥤ D} [G.Additive] [H.Additive]

/-- **Cohomology coefficient map.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$H^n(\tau_P):\mathcal H_{P,F}^n\to\mathcal H_{P,G}^n$.

Source: derived here. -/
def cohomologyCoefficientMap (τ : F ⟶ G) (n : ℕ) :
    cohomologyModels P F n ⟶ cohomologyModels P G n where
  app X := HomologicalComplex.homologyMap
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n
  naturality X Y f := by
    have h := congrArg (fun u => HomologicalComplex.homologyMap u n)
      ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).naturality (cochainMap P f))
    simpa only [HomologicalComplex.homologyMap_comp] using! h

@[simp]
theorem cohomologyCoefficientMap_app (τ : F ⟶ G) (n : ℕ) (X : C) :
    (cohomologyCoefficientMap P τ n).app X = HomologicalComplex.homologyMap
      ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n := rfl

/-- **Cohomology coefficient map id.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$H^n((1_F)_P)=1$.

Source: derived here. -/
@[simp]
theorem cohomologyCoefficientMap_id (n : ℕ) :
    cohomologyCoefficientMap P (𝟙 F) n = 𝟙 (cohomologyModels P F n) := by
  apply NatTrans.ext
  intro X
  change HomologicalComplex.homologyMap
      (((𝟙 F).mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n = 𝟙 _
  rw [NatTrans.mapHomologicalComplex_id, NatTrans.id_app, HomologicalComplex.homologyMap_id]

/-- **Cohomology coefficient map comp.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$H^n((\sigma\tau)_P)=H^n(\sigma_P)H^n(\tau_P)$.

Source: derived here. -/
theorem cohomologyCoefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (n : ℕ) :
    cohomologyCoefficientMap P (τ ≫ σ) n =
      cohomologyCoefficientMap P τ n ≫ cohomologyCoefficientMap P σ n := by
  apply NatTrans.ext
  intro X
  change HomologicalComplex.homologyMap
      (((τ ≫ σ).mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n =
    HomologicalComplex.homologyMap
      ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n ≫
    HomologicalComplex.homologyMap
      ((σ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n
  rw [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    HomologicalComplex.homologyMap_comp]

/-- **Cohomology comparison coefficient.**
Let $C,D$ be abelian, $P,Q$ chosen injective families, $F,G,H:C\to D$ additive and $n\in\mathbb N$.

$H^n(\tau_Q)\theta_F^n=\theta_G^n H^n(\tau_P)$.

Source: derived here. -/
@[reassoc]
theorem cohomologyComparison_coefficient (τ : F ⟶ G) (n : ℕ) (X : C) :
    (cohomologyComparison P Q F n).hom.app X ≫ (cohomologyCoefficientMap Q τ n).app X =
      (cohomologyCoefficientMap P τ n).app X ≫ (cohomologyComparison P Q G n).hom.app X := by
  have h := congrArg (fun u => HomologicalComplex.homologyMap u n)
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).naturality
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X)))
  simpa only [HomologicalComplex.homologyMap_comp] using! h

end CategoryTheory.InjectiveResolution.Selected
