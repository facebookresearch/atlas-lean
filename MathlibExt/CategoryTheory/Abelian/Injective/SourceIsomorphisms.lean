/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CohomologyModels

/-!
# **Source isomorphisms and injective model equivalences**

Augmented maps over a source isomorphism $e:X\cong Y$ and its inverse
form a cochain homotopy equivalence between the chosen injective models.
Every additive functor preserves this equivalence. The resulting model
and cohomology isomorphisms retain the original augmented map and agree
with the functorial source-isomorphism readers.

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
variable (P : ∀ X : C, InjectiveResolution X)

/-- **Augmented source homotopy equiv.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism. Take $\phi:P_X\to P_Y$, $\psi:P_Y\to P_X$ with $\phi\iota_X=\iota_Ys(e)$ and
$\psi\iota_Y=\iota_Xs(e^{-1})$.

$\phi\psi\simeq1,\quad\psi\phi\simeq1$.

Source: derived here. -/
def augmentedSourceHomotopyEquiv {X Y : C} (e : X ≅ Y)
    (φ : InjectiveResolution.Hom (P X) (P Y) e.hom)
    (ψ : InjectiveResolution.Hom (P Y) (P X) e.inv) :
    HomotopyEquiv (P X).cocomplex (P Y).cocomplex where
  hom := φ.hom
  inv := ψ.hom
  homotopyHomInvId := by
    apply InjectiveResolution.descHomotopy (𝟙 X)
    · rw [← Category.assoc, φ.ι_comp_hom, Category.assoc, ψ.ι_comp_hom,
        ← Category.assoc, ← (CochainComplex.single₀ C).map_comp, e.hom_inv_id]
    · rw [Category.comp_id, Functor.map_id, Category.id_comp]
  homotopyInvHomId := by
    apply InjectiveResolution.descHomotopy (𝟙 Y)
    · rw [← Category.assoc, ψ.ι_comp_hom, Category.assoc, φ.ι_comp_hom,
        ← Category.assoc, ← (CochainComplex.single₀ C).map_comp, e.inv_hom_id]
    · rw [Category.comp_id, Functor.map_id, Category.id_comp]

@[simp]
theorem augmentedSourceHomotopyEquiv_hom {X Y : C} (e : X ≅ Y)
    (φ : InjectiveResolution.Hom (P X) (P Y) e.hom)
    (ψ : InjectiveResolution.Hom (P Y) (P X) e.inv) :
    (augmentedSourceHomotopyEquiv P e φ ψ).hom = φ.hom := rfl

/-- **Source homotopy equiv.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$e:X\cong Y\Longrightarrow P_X\simeq P_Y$.

Source: derived here. -/
def sourceHomotopyEquiv {X Y : C} (e : X ≅ Y) :
    HomotopyEquiv (P X).cocomplex (P Y).cocomplex :=
  augmentedSourceHomotopyEquiv P e (augmentedMap P e.hom) (augmentedMap P e.inv)

@[simp]
theorem sourceHomotopyEquiv_hom {X Y : C} (e : X ≅ Y) :
    (sourceHomotopyEquiv P e).hom = cochainMap P e.hom := rfl

@[simp]
theorem sourceHomotopyEquiv_inv {X Y : C} (e : X ≅ Y) :
    (sourceHomotopyEquiv P e).inv = cochainMap P e.inv := rfl

/-- **Source homotopy equiv augmentation.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$m_P(e)\iota_X=\iota_Ys(e)$.

Source: derived here. -/
@[reassoc]
theorem sourceHomotopyEquiv_augmentation {X Y : C} (e : X ≅ Y) :
    (P X).ι ≫ (sourceHomotopyEquiv P e).hom =
      (CochainComplex.single₀ C).map e.hom ≫ (P Y).ι :=
  cochainMap_augmentation P e.hom

/-- **Source iso eq homotopy equiv.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$\mathcal M_P(e)=[m_P(e)]$.

Source: derived here. -/
theorem sourceIso_eq_homotopyEquiv {X Y : C} (e : X ≅ Y) :
    sourceIso P e = HomotopyCategory.isoOfHomotopyEquiv (sourceHomotopyEquiv P e) := by
  apply Iso.ext
  rfl

/-- **Source homotopy equiv identity.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$m_P(1_X)\simeq1_{P_X}$.

Source: derived here. -/
def sourceHomotopyEquiv_identity (X : C) :
    Homotopy (sourceHomotopyEquiv P (Iso.refl X)).hom (𝟙 (P X).cocomplex) :=
  cochainMapIdHomotopy P X

/-- **Source homotopy equiv composition.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$m_P(fe)\simeq m_P(f)m_P(e)$.

Source: derived here. -/
def sourceHomotopyEquiv_composition {X Y Z : C} (e : X ≅ Y) (f : Y ≅ Z) :
    Homotopy (sourceHomotopyEquiv P (e ≪≫ f)).hom
      ((sourceHomotopyEquiv P e).hom ≫ (sourceHomotopyEquiv P f).hom) :=
  cochainMapCompHomotopy P e.hom f.hom

/-- **Quotient map is iso of augmented.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism. The source map $e:X\cong Y$ is an isomorphism and $\phi\iota_X=\iota_Ys(e)$; for the
cohomology reader take $n\in\mathbb N$.

$e:X\cong Y\Longrightarrow[\phi]\text{ invertible}$.

Source: derived here. -/
theorem quotientMap_isIso_of_augmented {X Y : C} (e : X ≅ Y)
    (φ : InjectiveResolution.Hom (P X) (P Y) e.hom) :
    IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).map φ.hom) := by
  rw [← models_map_of_augmented P φ]
  infer_instance

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **Mapped source homotopy equiv.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$P_X\simeq P_Y\Longrightarrow FP_X\simeq FP_Y$.

Source: derived here. -/
def mappedSourceHomotopyEquiv {X Y : C} (e : X ≅ Y) :
    HomotopyEquiv
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex)
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P Y).cocomplex) :=
  F.mapHomotopyEquiv (sourceHomotopyEquiv P e)

/-- **Mapped source homotopy equiv hom.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$F(m_P(e)):FP_X\to FP_Y$.

Source: derived here. -/
@[simp]
theorem mappedSourceHomotopyEquiv_hom {X Y : C} (e : X ≅ Y) :
    (mappedSourceHomotopyEquiv P F e).hom =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P e.hom) := rfl

/-- **Coefficient source iso eq homotopy equiv.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism.

$\mathcal M_{P,F}(e)=[F(m_P(e))]$.

Source: derived here. -/
theorem coefficientSourceIso_eq_homotopyEquiv {X Y : C} (e : X ≅ Y) :
    (coefficientModels P F).mapIso e =
      HomotopyCategory.isoOfHomotopyEquiv (mappedSourceHomotopyEquiv P F e) := by
  apply Iso.ext
  exact coefficientModels_map P F e.hom

/-- **Coefficient map is iso of augmented.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism. The source map $e:X\cong Y$ is an isomorphism and $\phi\iota_X=\iota_Ys(e)$; for the
cohomology reader take $n\in\mathbb N$.

$[F(\phi)]\text{ is invertible}$.

Source: derived here. -/
theorem coefficientMap_isIso_of_augmented {X Y : C} (e : X ≅ Y)
    (φ : InjectiveResolution.Hom (P X) (P Y) e.hom) :
    IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)) := by
  rw [← coefficientModels_map_of_augmented P F φ]
  infer_instance

/-- **Cohomology map is iso of augmented.**
Let $C,D$ be abelian, $P$ a chosen family, $F:C\to D$ additive and $e:X\cong Y$ a source
isomorphism. The source map $e:X\cong Y$ is an isomorphism and $\phi\iota_X=\iota_Ys(e)$; for the
cohomology reader take $n\in\mathbb N$.

$H^n(F\phi)\text{ is invertible}$.

Source: derived here. -/
theorem cohomologyMap_isIso_of_augmented {X Y : C} (e : X ≅ Y)
    (φ : InjectiveResolution.Hom (P X) (P Y) e.hom) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n) := by
  rw [← cohomologyModels_map_of_augmented P F n φ]
  infer_instance

end CategoryTheory.InjectiveResolution.Selected
