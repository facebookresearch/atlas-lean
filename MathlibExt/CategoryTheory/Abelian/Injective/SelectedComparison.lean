/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedModels

/-!
# **Comparisons of injective model families**

Two chosen families $P$ and $Q$ are naturally isomorphic in the homotopy
category by the identity-base descents. The comparisons satisfy
$\theta_{P,P}=1$ and $\theta_{Q,R}\circ\theta_{P,Q}=\theta_{P,R}$.
Source isomorphisms retain their original augmentation equations, and the
canonical chosen-resolution charts agree with these comparisons.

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
variable (P Q R : ∀ X : C, InjectiveResolution X)

/-- **Comparison component.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{P,Q,X}:[P_X]\cong[Q_X]$.

Source: derived here. -/
def comparisonComponent (X : C) :
    (models P).obj X ≅ (models Q).obj X :=
  HomotopyCategory.isoOfHomotopyEquiv (InjectiveResolution.homotopyEquiv (P X) (Q X))

@[simp]
theorem comparisonComponent_hom (X : C) :
    (comparisonComponent P Q X).hom =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (Q X) (P X)) := rfl

@[simp]
theorem comparisonComponent_inv (X : C) :
    (comparisonComponent P Q X).inv =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (P X) (Q X)) := rfl

/-- **Comparison augmentation.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$b_{P,Q,X}\iota_X^P=\iota_X^Q$.

Source: derived here. -/
@[reassoc]
theorem comparison_augmentation (X : C) :
    (P X).ι ≫ InjectiveResolution.desc (𝟙 X) (Q X) (P X) = (Q X).ι := by
  rw [InjectiveResolution.desc_commutes, Functor.map_id, Category.id_comp]

/-- **Comparison cochain homotopy.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$b_{P,Q,Y}m_P(f)\simeq m_Q(f)b_{P,Q,X}$.

Source: derived here. -/
def comparisonCochainHomotopy {X Y : C} (f : X ⟶ Y) :
    Homotopy
      (cochainMap P f ≫ InjectiveResolution.desc (𝟙 Y) (Q Y) (P Y))
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X) ≫ cochainMap Q f) := by
  apply InjectiveResolution.descHomotopy f
  · simp only [Category.assoc, cochainMap_augmentation_assoc, cochainMap_augmentation,
      InjectiveResolution.desc_commutes_assoc, InjectiveResolution.desc_commutes,
      Functor.map_id, Category.id_comp]
  · simp only [Category.assoc, cochainMap_augmentation_assoc, cochainMap_augmentation,
      InjectiveResolution.desc_commutes_assoc, InjectiveResolution.desc_commutes,
      Functor.map_id, Category.id_comp]

/-- **Comparison component naturality.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_Y\mathcal M_P(f)=\mathcal M_Q(f)\theta_X$.

Source: derived here. -/
@[reassoc]
theorem comparisonComponent_naturality {X Y : C} (f : X ⟶ Y) :
    (models P).map f ≫ (comparisonComponent P Q Y).hom =
      (comparisonComponent P Q X).hom ≫ (models Q).map f := by
  rw [models_map, comparisonComponent_hom, comparisonComponent_hom, models_map,
    ← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_comp,
    ← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ (comparisonCochainHomotopy P Q f)

/-- **Comparison.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{P,Q}:\mathcal M_P\cong\mathcal M_Q$.

Source: derived here. -/
def comparison : models P ≅ models Q :=
  NatIso.ofComponents (comparisonComponent P Q) (by
    intro X Y f
    exact comparisonComponent_naturality P Q f)

@[simp]
theorem comparison_app (X : C) :
    (comparison P Q).app X = comparisonComponent P Q X := rfl

/-- **Comparison self.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{P,P}=1$.

Source: derived here. -/
@[simp]
theorem comparison_self : comparison P P = Iso.refl (models P) := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (P X) (P X)) = 𝟙 _
  rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_id]
  exact HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descIdHomotopy X (P X))

/-- **Comparison trans.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{Q,R}\theta_{P,Q}=\theta_{P,R}$.

Source: derived here. -/
theorem comparison_trans : comparison P Q ≪≫ comparison Q R = comparison P R := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X)) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X) (R X) (Q X)) =
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (R X) (P X))
  rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_comp]
  apply HomotopyCategory.eq_of_homotopy
  simpa only [Category.id_comp] using
    (InjectiveResolution.descCompHomotopy (𝟙 X) (𝟙 X) (P X) (Q X) (R X)).symm

/-- **Comparison symm.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{P,Q}^{-1}=\theta_{Q,P}$.

Source: derived here. -/
theorem comparison_symm : (comparison P Q).symm = comparison Q P := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  rfl

/-- **Comparison hom trans.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{Q,R,X}\theta_{P,Q,X}=\theta_{P,R,X}$.

Source: derived here. -/
@[reassoc]
theorem comparison_hom_trans (X : C) :
    (comparison P Q).hom.app X ≫ (comparison Q R).hom.app X =
      (comparison P R).hom.app X := by
  have h := congrArg (fun e => e.hom.app X) (comparison_trans P Q R)
  exact h

/-- **Comparison hom inv.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{Q,P,X}\theta_{P,Q,X}=1$.

Source: derived here. -/
@[reassoc]
theorem comparison_hom_inv (X : C) :
    (comparison P Q).hom.app X ≫ (comparison Q P).hom.app X = 𝟙 _ := by
  simpa only [comparison_self, Iso.refl_hom, NatTrans.id_app] using
    comparison_hom_trans P Q P X

/-- **Source iso.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families. Take an actual source
isomorphism $e:X\cong Y$.

$\mathcal M_P(e):\mathcal M_P(X)\cong\mathcal M_P(Y)$.

Source: derived here. -/
def sourceIso {X Y : C} (e : X ≅ Y) : (models P).obj X ≅ (models P).obj Y :=
  (models P).mapIso e

@[simp]
theorem sourceIso_hom {X Y : C} (e : X ≅ Y) :
    (sourceIso P e).hom = (models P).map e.hom := rfl

@[simp]
theorem sourceIso_inv {X Y : C} (e : X ≅ Y) :
    (sourceIso P e).inv = (models P).map e.inv := rfl

/-- **Source iso comparison.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_Y\mathcal M_P(e)=\mathcal M_Q(e)\theta_X$.

Source: derived here. -/
@[reassoc]
theorem sourceIso_comparison {X Y : C} (e : X ≅ Y) :
    (sourceIso P e).hom ≫ (comparison P Q).hom.app Y =
      (comparison P Q).hom.app X ≫ (sourceIso Q e).hom :=
  (comparison P Q).hom.naturality e.hom

variable [HasInjectiveResolutions C]

/-- **Canonical iso comparison.**
Let $C$ be abelian and $P,Q,R$ chosen injective resolution families.

$\theta_{P,Q}c_P=c_Q$.

Source: derived here. -/
theorem canonicalIso_comparison : canonicalIso P ≪≫ comparison P Q = canonicalIso Q := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (P X).iso.hom ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (Q X) (P X)) = (Q X).iso.hom
  have h := InjectiveResolution.iso_hom_naturality (𝟙 X) (P X) (Q X)
    (InjectiveResolution.desc (𝟙 X) (Q X) (P X))
    (InjectiveResolution.desc_commutes_zero (𝟙 X) (Q X) (P X))
  simpa only [Functor.map_id, Category.id_comp] using h.symm

end CategoryTheory.InjectiveResolution.Selected
