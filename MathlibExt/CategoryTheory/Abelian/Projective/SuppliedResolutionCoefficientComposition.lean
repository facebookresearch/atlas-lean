/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorComposition
public import MathlibExt.Algebra.Homology.HomotopyCategory.MapFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Composition of supplied resolution comparisons

Choose projective resolution families $P_X\to X$, $Q_Y\to Y$, and $T_Z\to Z$. For additive exact
coefficient functors $F,G$ preserving projectives, the comparisons $\chi_{F,X}:F(P_X)\to
Q_{F(X)}$ and $\chi_{G,F(X)}:G(Q_{F(X)})\to T_{GF(X)}$ give the same homotopy-class map as
direct transport: $\chi_{G,F(X)}\,G(\chi_{F,X})=\chi_{GF,X}\mu_{F,G,P_X}$. The pointwise
equality is the equality of the corresponding natural transformations.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]

/-- Let $P_X\to X$, $Q_Y\to Y$ and $S_Z\to Z$ be supplied projective-resolution families in abelian
categories, and let $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal E$ be additive
functors preserving homology and projectives. In the homotopy category write
$\chi_{F,X}:\overline F(P_X)\cong Q_{F(X)}$ and $\chi_{G,Y}:\overline G(Q_Y)\cong S_{G(Y)}$ for
their augmentation comparisons. If $\mu_{F,G,P_X}:\overline G\,\overline
F(P_X)\cong\overline{GF}(P_X)$ is coefficient-composition comparison, then
$\chi_{G,F(X)}\overline G(\chi_{F,X})=\chi_{GF,X}\mu_{F,G,P_X}$.

Source: derived here.
-/
theorem suppliedCoefficientComparison_comp_app
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (S : ∀ Z : E, ProjectiveResolution Z) (X : C) :
    (G.mapHomotopyCategory (.down ℕ)).map ((suppliedCoefficientComparison F P Q).hom.app X) ≫
        (suppliedCoefficientComparison G Q S).hom.app (F.obj X) =
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.down ℕ)).hom.app
          ((suppliedModels P).obj X) ≫
        (suppliedCoefficientComparison (F ⋙ G) P S).hom.app X := by
  rw [suppliedCoefficientComparison_hom_app, mapHomotopyCategory_resolutionMap,
    suppliedCoefficientComparison_hom_app,
    Functor.mapHomotopyCategoryCompIso_original_hom, suppliedCoefficientComparison_hom_app,
    ← (HomotopyCategory.quotient E _).map_comp,
    ← (HomotopyCategory.quotient E _).map_comp]
  let η := Hom.cast
    (G.mapProjectiveResolutionHom
      (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))))
    (G.map_id (F.obj X))
  let φ := Hom.cast (Hom.comp η
    (liftHom (𝟙 (G.obj (F.obj X))) (G.mapProjectiveResolution (Q (F.obj X)))
      (S (G.obj (F.obj X))))) (Category.id_comp (𝟙 (G.obj (F.obj X))))
  let ψ := Hom.cast
    (Hom.comp (F.mapProjectiveResolutionCompHom G (P X))
      (liftHom (𝟙 (G.obj (F.obj X))) ((F ⋙ G).mapProjectiveResolution (P X))
        (S (G.obj (F.obj X))))) (Category.id_comp (𝟙 (G.obj (F.obj X))))
  have h := HomotopyCategory.eq_of_homotopy φ.hom ψ.hom
    (liftHomotopy (𝟙 (G.obj (F.obj X))) _ _ φ.hom_comp_π ψ.hom_comp_π)
  simpa only [φ, ψ, η, Hom.cast_hom, Hom.comp_hom,
    Functor.mapProjectiveResolutionHom_hom, liftHom_hom,
    Functor.mapProjectiveResolutionCompHom, Functor.mapProjectiveResolutionCompIso] using h

/-- Let $P_X\to X$, $Q_Y\to Y$ and $S_Z\to Z$ be supplied projective-resolution families in abelian
categories, and let $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal E$ be additive
functors preserving homology and projectives. In the homotopy category write
$\chi_{F,X}:\overline F(P_X)\cong Q_{F(X)}$ and $\chi_{G,Y}:\overline G(Q_Y)\cong S_{G(Y)}$ for
their augmentation comparisons. The pointwise comparisons form natural transformations on $X$.
With $\mu_{F,G}:\overline G\,\overline F\cong\overline{GF}$, their composition law is
$\chi_G\,\overline G(\chi_F)=\chi_{GF}\mu_{F,G}$, with the functor associators included.

Source: derived here.
-/
theorem suppliedCoefficientComparison_comp
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (S : ∀ Z : E, ProjectiveResolution Z) :
    (Functor.associator (suppliedModels P) (F.mapHomotopyCategory (.down ℕ))
        (G.mapHomotopyCategory (.down ℕ))).inv ≫
      whiskerRight (suppliedCoefficientComparison F P Q).hom (G.mapHomotopyCategory (.down ℕ)) ≫
      (Functor.associator F (suppliedModels Q) (G.mapHomotopyCategory (.down ℕ))).hom ≫
      whiskerLeft F (suppliedCoefficientComparison G Q S).hom ≫
      (Functor.associator F G (suppliedModels S)).inv =
    whiskerLeft (suppliedModels P)
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.down ℕ)).hom ≫
      (suppliedCoefficientComparison (F ⋙ G) P S).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.associator, whiskerRight, whiskerLeft,
    Category.id_comp, Category.comp_id] using
      suppliedCoefficientComparison_comp_app F G P Q S X

end CategoryTheory.ProjectiveResolution
