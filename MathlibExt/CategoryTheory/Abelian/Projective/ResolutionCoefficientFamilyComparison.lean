/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyCoherence

/-!
# Resolution-family changes in coefficient naturality

For a coefficient transformation $\tau:F\Rightarrow G$ between additive functors
preserving homology and projectives, let $\kappa$ and $\kappa'$ be its transported
maps on two pairs of supplied projective-resolution models. Any augmented identity
comparisons $a_F:Q_F\to R_F$ and $a_G:Q_G\to R_G$ give a chain homotopy
$\kappa'a_F\simeq a_G\kappa$.

The existing supplied-family comparison isomorphisms therefore intertwine the two
family coefficient transformations as a natural transformation equality. Their
graded Ext maps agree through the actual comparison maps in every degree and target.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X)
variable (QF RF : ProjectiveResolution (F.obj X))
variable (QG RG : ProjectiveResolution (G.obj X))

/-- Let $P\to X$ and $Q_F,R_F\to F(X)$, $Q_G,R_G\to G(X)$ be projective resolutions
for additive homology- and projective-preserving functors. The maps $\kappa,\kappa'$
of $\tau:F\Rightarrow G$ transported through given augmented comparisons satisfy
$\kappa'a_F\simeq a_G\kappa$ for any augmented identity maps $a_F:Q_F\to R_F$,
$a_G:Q_G\to R_G$.

Source: derived here.
-/
def coefficientConjugateFamilyComparisonHomotopy
    (ψQF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φQG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψRF : ProjectiveResolution.Hom RF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φRG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) RG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (aF : ProjectiveResolution.Hom QF RF (𝟙 (F.obj X)))
    (aG : ProjectiveResolution.Hom QG RG (𝟙 (G.obj X))) :
    Homotopy
      (aF.hom ≫ (coefficientConjugateHom P RF RG ψRF φRG τ).hom)
      ((coefficientConjugateHom P QF QG ψQF φQG τ).hom ≫ aG.hom) := by
  let κ := coefficientConjugateHom P QF QG ψQF φQG τ
  let κ' := coefficientConjugateHom P RF RG ψRF φRG τ
  let left := (aF.comp κ').cast (Category.id_comp (τ.app X))
  let right := (κ.comp aG).cast (Category.comp_id (τ.app X))
  exact liftHomotopy (τ.app X) left.hom right.hom left.hom_comp_π right.hom_comp_π

section Families

variable (P : ∀ X : C, ProjectiveResolution X)
variable (QF RF QG RG : ∀ Z : D, ProjectiveResolution Z)
variable (ψQF : ∀ X : C, ProjectiveResolution.Hom (QF (F.obj X))
  (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
variable (φQG : ∀ X : C, ProjectiveResolution.Hom (G.mapProjectiveResolution (P X))
  (QG (G.obj X)) (𝟙 (G.obj X)))
variable (ψRF : ∀ X : C, ProjectiveResolution.Hom (RF (F.obj X))
  (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
variable (φRG : ∀ X : C, ProjectiveResolution.Hom (G.mapProjectiveResolution (P X))
  (RG (G.obj X)) (𝟙 (G.obj X)))

/-- For supplied projective-resolution families $Q^F,R^F,Q^G,R^G$ and a coefficient
transformation $\tau:F\Rightarrow G$ of additive homology- and projective-preserving
functors, the existing family comparisons $c_F,c_G$ satisfy
$K'_{\tau}(c_FF)=(c_GG)K_{\tau}$ between the two transported family transformations.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_comparison (τ : F ⟶ G) :
    Functor.whiskerLeft F (suppliedComparison QF RF).hom ≫
        coefficientConjugateFamilyNatTrans P RF RG ψRF φRG τ =
      coefficientConjugateFamilyNatTrans P QF QG ψQF φQG τ ≫
        Functor.whiskerLeft G (suppliedComparison QG RG).hom := by
  ext X
  let aF := liftHom (𝟙 (F.obj X)) (QF (F.obj X)) (RF (F.obj X))
  let aG := liftHom (𝟙 (G.obj X)) (QG (G.obj X)) (RG (G.obj X))
  let κ := coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X))
    (ψQF X) (φQG X) τ
  let κ' := coefficientConjugateHom (P X) (RF (F.obj X)) (RG (G.obj X))
    (ψRF X) (φRG X) τ
  change (suppliedComparison QF RF).hom.app (F.obj X) ≫
      (HomotopyCategory.quotient D _).map κ'.hom =
    (HomotopyCategory.quotient D _).map κ.hom ≫
      (suppliedComparison QG RG).hom.app (G.obj X)
  rw [suppliedComparison_hom_app_of_hom QF RF _ aF,
    suppliedComparison_hom_app_of_hom QG RG _ aG]
  calc
    _ = (HomotopyCategory.quotient D _).map (aF.hom ≫ κ'.hom) :=
      ((HomotopyCategory.quotient D _).map_comp _ _).symm
    _ = (HomotopyCategory.quotient D _).map (κ.hom ≫ aG.hom) :=
      HomotopyCategory.eq_of_homotopy _ _
        (coefficientConjugateFamilyComparisonHomotopy (P X)
          (QF (F.obj X)) (RF (F.obj X)) (QG (G.obj X)) (RG (G.obj X))
          (ψQF X) (φQG X) (ψRF X) (φRG X) τ aF aG)
    _ = _ := (HomotopyCategory.quotient D _).map_comp _ _

end Families

section Ext

variable [HasExt.{w} D] {M : D}

/-- For projective comparison models of additive homology- and projective-preserving
functors and transported maps $\kappa,\kappa'$ of $\tau:F\Rightarrow G$, any augmented
identity comparisons $a_F,a_G$ between the two models satisfy
$a_F^*\kappa'^*\xi=\kappa^*a_G^*\xi$ on every $\operatorname{Ext}^n(G(X),M)$.

Source: derived here.
-/
theorem coefficientConjugateFamilyComparison_chainExtAction
    (ψQF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φQG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψRF : ProjectiveResolution.Hom RF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φRG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) RG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (aF : ProjectiveResolution.Hom QF RF (𝟙 (F.obj X)))
    (aG : ProjectiveResolution.Hom QG RG (𝟙 (G.obj X)))
    (n : ℕ) (ξ : Ext.{w} (G.obj X) M n) :
    chainExtAction QF RF aF.hom M n
        (chainExtAction RF RG (coefficientConjugateHom P RF RG ψRF φRG τ).hom M n ξ) =
      chainExtAction QF QG (coefficientConjugateHom P QF QG ψQF φQG τ).hom M n
        (chainExtAction QG RG aG.hom M n ξ) := by
  rw [← chainExtAction_comp, ← chainExtAction_comp]
  exact chainExtAction_homotopy QF RG
    (coefficientConjugateFamilyComparisonHomotopy P QF RF QG RG
      ψQF φQG ψRF φRG τ aF aG) n ξ

end Ext

end CategoryTheory.ProjectiveResolution
