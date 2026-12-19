/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison

/-!
# **Nat-indexed injective model families**

Let $P_X$ be a chosen injective resolution of each object $X$ in an abelian
category. A source morphism $f:X\to Y$ has a descent $P(f):P_X\to P_Y$ with
$P(f)\circ\iota_X=\iota_Y\circ s(f)$, where $s$ is the degree-zero complex.
Descents with the same augmented base are homotopic. Their homotopy
classes form an additive functor, and the chosen-resolution comparison
is natural for the entire family.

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

universe u v

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : ∀ X : C, InjectiveResolution X)

/-- **Cochain map.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(f):P_X\to P_Y$.

Source: derived here. -/
def cochainMap {X Y : C} (f : X ⟶ Y) :
    (P X).cocomplex ⟶ (P Y).cocomplex :=
  InjectiveResolution.desc f (P Y) (P X)

/-- **Cochain map augmentation.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(f)\circ\iota_X=\iota_Y\circ s(f)$.

Source: derived here. -/
@[reassoc]
theorem cochainMap_augmentation {X Y : C} (f : X ⟶ Y) :
    (P X).ι ≫ cochainMap P f = (CochainComplex.single₀ C).map f ≫ (P Y).ι :=
  InjectiveResolution.desc_commutes f (P Y) (P X)

/-- **Cochain map zero augmentation.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(f)^0\circ\iota_X^0=\iota_Y^0\circ f$.

Source: derived here. -/
@[reassoc]
theorem cochainMap_zero_augmentation {X Y : C} (f : X ⟶ Y) :
    (P X).ι.f 0 ≫ (cochainMap P f).f 0 = f ≫ (P Y).ι.f 0 :=
  InjectiveResolution.desc_commutes_zero f (P Y) (P X)

/-- **Augmented map.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$\iota_Y\circ s(f)=m_P(f)\circ\iota_X$.

Source: derived here. -/
def augmentedMap {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (P X) (P Y) f :=
  InjectiveResolution.descHom f (P X) (P Y)

@[simp]
theorem augmentedMap_hom {X Y : C} (f : X ⟶ Y) :
    (augmentedMap P f).hom = cochainMap P f := rfl

/-- **Cochain map homotopy.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map. Here $g:P_X\to P_Y$
has the same augmented base: $g\iota_X=\iota_Ys(f)$.

$m_P(f)\simeq g$.

Source: derived here. -/
def cochainMapHomotopy {X Y : C} (f : X ⟶ Y)
    (g : (P X).cocomplex ⟶ (P Y).cocomplex)
    (hg : (P X).ι ≫ g = (CochainComplex.single₀ C).map f ≫ (P Y).ι) :
    Homotopy (cochainMap P f) g :=
  InjectiveResolution.descHomotopy f _ _ (cochainMap_augmentation P f) hg

/-- **Cochain map id homotopy.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(1_X)\simeq1_{P_X}$.

Source: derived here. -/
def cochainMapIdHomotopy (X : C) :
    Homotopy (cochainMap P (𝟙 X)) (𝟙 (P X).cocomplex) :=
  InjectiveResolution.descIdHomotopy X (P X)

/-- **Cochain map comp homotopy.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(gf)\simeq m_P(g)m_P(f)$.

Source: derived here. -/
def cochainMapCompHomotopy {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Homotopy (cochainMap P (f ≫ g)) (cochainMap P f ≫ cochainMap P g) :=
  InjectiveResolution.descCompHomotopy f g (P X) (P Y) (P Z)

/-- **Models.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$\mathcal M_P:C\to\operatorname{Ho}(C)$.

Source: derived here. -/
def models : C ⥤ HomotopyCategory C (ComplexShape.up ℕ) where
  obj X := (HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj (P X).cocomplex
  map f := (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P f)
  map_id X := by
    rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_id]
    exact HomotopyCategory.eq_of_homotopy _ _ (cochainMapIdHomotopy P X)
  map_comp f g := by
    rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_comp]
    exact HomotopyCategory.eq_of_homotopy _ _ (cochainMapCompHomotopy P f g)

@[simp]
theorem models_obj (X : C) :
    (models P).obj X =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj (P X).cocomplex := rfl

@[simp]
theorem models_map {X Y : C} (f : X ⟶ Y) :
    (models P).map f =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P f) := rfl

/-- **Models map of augmented.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map. The map $\phi:P_X\to
P_Y$ is augmented over $f:X\to Y$, so $\phi\iota_X=\iota_Ys(f)$.

$\mathcal M_P(f)=[\phi]$.

Source: derived here. -/
theorem models_map_of_augmented {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    (models P).map f =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map φ.hom :=
  HomotopyCategory.eq_of_homotopy _ _
    (cochainMapHomotopy P f φ.hom φ.ι_comp_hom)

/-- **Cochain map add homotopy.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$m_P(f+g)\simeq m_P(f)+m_P(g)$.

Source: derived here. -/
def cochainMapAddHomotopy {X Y : C} (f g : X ⟶ Y) :
    Homotopy (cochainMap P (f + g)) (cochainMap P f + cochainMap P g) := by
  apply cochainMapHomotopy P (f + g)
  rw [Preadditive.comp_add, cochainMap_augmentation, cochainMap_augmentation,
    ← Preadditive.add_comp, ← (CochainComplex.single₀ C).map_add]

/-- **Additive selected model functor.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$\mathcal M_P(f+g)=\mathcal M_P(f)+\mathcal M_P(g)$.

Source: derived here. -/
instance : (models P).Additive where
  map_add {X Y} {f g} := by
    change (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P (f + g)) =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P f) +
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P g)
    rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_add]
    exact HomotopyCategory.eq_of_homotopy _ _ (cochainMapAddHomotopy P f g)

/-- **Quotient map zero of augmentation.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$g\iota_X=0\Longrightarrow[g]=0$.

Source: derived here. -/
theorem quotientMap_zero_of_augmentation {X Y : C}
    (g : (P X).cocomplex ⟶ (P Y).cocomplex) (hg : (P X).ι ≫ g = 0) :
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map g = 0 := by
  have h := HomotopyCategory.eq_of_homotopy _ _
    (InjectiveResolution.descHomotopyZero g hg)
  simpa only [Functor.map_zero] using h

/-- **Has injective resolutions.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$(P_X)_{X\in C}\Longrightarrow\forall X,\ X\text{ has an injective resolution}$.

Source: derived here. -/
theorem hasInjectiveResolutions : HasInjectiveResolutions C where
  out X := ⟨⟨P X⟩⟩

variable [HasInjectiveResolutions C]

/-- **Canonical iso.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$\mathcal I\cong\mathcal M_P$.

Source: derived here. -/
def canonicalIso : injectiveResolutions C ≅ models P :=
  NatIso.ofComponents (fun X => (P X).iso) (by
    intro X Y f
    exact InjectiveResolution.iso_hom_naturality f (P X) (P Y)
      (cochainMap P f) (cochainMap_zero_augmentation P f))

@[simp]
theorem canonicalIso_app (X : C) : (canonicalIso P).app X = (P X).iso := rfl

/-- **Canonical iso hom naturality.**
Let $C$ be abelian, $P$ a chosen injective family and $f:X\to Y$ a source map.

$\mathcal M_P(f)c_X=c_Y\mathcal I(f)$.

Source: derived here. -/
@[reassoc]
theorem canonicalIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    (injectiveResolutions C).map f ≫ (canonicalIso P).hom.app Y =
      (canonicalIso P).hom.app X ≫ (models P).map f :=
  (canonicalIso P).hom.naturality f

end CategoryTheory.InjectiveResolution.Selected
