/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Naturality of supplied resolution coefficient comparisons

Choose projective resolution families $P_X\to X$ and $Q_Y\to Y$. For additive exact functors
$F,G$ preserving projectives and $\tau:F\Rightarrow G$, the homotopy-class comparisons satisfy
$Q(\tau_X)\chi_{F,X}=\chi_{G,X}\overline\tau_{P_X}$. Both sides have augmented base $\tau_X$.
Their pointwise equality is the whole natural transformation equality for the supplied
resolution families.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]

/-- Let $P_X\to X$ and $Q_Y\to Y$ be supplied projective-resolution families in abelian categories,
and let $\tau:F\Rightarrow G$ be a transformation of additive functors preserving homology and
projectives. Write $\widehat Q$ for the functor on homotopy classes supplied by $Q$,
$\chi_{F,X}:\overline F(P_X)\cong Q_{F(X)}$ for augmentation comparison, and
$\overline\tau_{P_X}$ for the induced homotopy-class map. The coefficient square is $\widehat
Q(\tau_X)\chi_{F,X}=\chi_{G,X}\overline\tau_{P_X}$.

Source: derived here.
-/
theorem suppliedCoefficientComparison_natTrans_app
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (τ : F ⟶ G) (X : C) :
    (suppliedCoefficientComparison F P Q).hom.app X ≫ (suppliedModels Q).map (τ.app X) =
      (τ.mapHomotopyCategory (.down ℕ)).app ((suppliedModels P).obj X) ≫
        (suppliedCoefficientComparison G P Q).hom.app X := by
  have hτ : (τ.mapHomotopyCategory (.down ℕ)).app
      ((HomotopyCategory.quotient C _).obj (P X).complex) =
    (HomotopyCategory.quotient D _).map
      ((τ.mapHomologicalComplex (.down ℕ)).app (P X).complex) := rfl
  rw [suppliedCoefficientComparison_hom_app, suppliedModels_map, hτ,
    suppliedCoefficientComparison_hom_app, ← (HomotopyCategory.quotient D _).map_comp,
    ← (HomotopyCategory.quotient D _).map_comp]
  let φ := Hom.cast (Hom.comp
    (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X)))
    (liftHom (τ.app X) (Q (F.obj X)) (Q (G.obj X)))) (Category.id_comp (τ.app X))
  let ψ := Hom.cast (Hom.comp (NatTrans.mapProjectiveResolution (P X) τ)
    (liftHom (𝟙 (G.obj X)) (G.mapProjectiveResolution (P X)) (Q (G.obj X))))
    (Category.comp_id (τ.app X))
  have h := HomotopyCategory.eq_of_homotopy φ.hom ψ.hom
    (liftHomotopy (τ.app X) _ _ φ.hom_comp_π ψ.hom_comp_π)
  simpa only [φ, ψ, Hom.cast_hom, Hom.comp_hom, liftHom_hom,
    NatTrans.mapProjectiveResolution_hom] using h

/-- Let $P_X\to X$ and $Q_Y\to Y$ be supplied projective-resolution families in abelian categories,
and let $\tau:F\Rightarrow G$ be a transformation of additive functors preserving homology and
projectives. Write $\widehat Q$ for the functor on homotopy classes supplied by $Q$,
$\chi_{F,X}:\overline F(P_X)\cong Q_{F(X)}$ for augmentation comparison, and
$\overline\tau_{P_X}$ for the induced homotopy-class map. On the full object family, this gives
the natural transformation square $\widehat Q(\tau)\chi_F=\chi_G\overline\tau_P$.

Source: derived here.
-/
theorem suppliedCoefficientComparison_natTrans
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (τ : F ⟶ G) :
    (suppliedCoefficientComparison F P Q).hom ≫ Functor.whiskerRight τ (suppliedModels Q) =
      Functor.whiskerLeft (suppliedModels P) (τ.mapHomotopyCategory (.down ℕ)) ≫
        (suppliedCoefficientComparison G P Q).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.whiskerRight, Functor.whiskerLeft] using
    suppliedCoefficientComparison_natTrans_app P Q τ X

end CategoryTheory.ProjectiveResolution
