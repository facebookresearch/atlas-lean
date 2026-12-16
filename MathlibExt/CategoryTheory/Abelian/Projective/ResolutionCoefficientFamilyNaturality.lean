/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientConjugateNaturality
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoherence

/-!
# Coefficient transformations on supplied resolution families

Let $P_X\to X$, $Q^F_Z\to Z$ and $Q^G_Z\to Z$ be projective-resolution families
in abelian categories, and let $\tau:F\Rightarrow G$ be a transformation of additive
functors preserving homology and projectives. Given augmented identity comparisons
$\psi^F_X:Q^F_{F(X)}\to F(P_X)$ and $\phi^G_X:G(P_X)\to Q^G_{G(X)}$, put
$\kappa_X=\phi^G_X\tau_{P_X}\psi^F_X$.

The homotopy classes of $\kappa_X$ form a natural transformation between the existing
supplied-model functors $\widehat Q^F F$ and $\widehat Q^G G$. Every augmented lift
of $\tau_X$ represents the same component. For any source map $f:X\to Y$ and
augmented lifts $a_F,a_G$ of $F(f),G(f)$, the naturality square
$\kappa_Ya_F\simeq a_G\kappa_X$ has a chain homotopy.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X Y : C} (PX : ProjectiveResolution X) (PY : ProjectiveResolution Y)
variable (QFX : ProjectiveResolution (F.obj X)) (QFY : ProjectiveResolution (F.obj Y))
variable (QGX : ProjectiveResolution (G.obj X)) (QGY : ProjectiveResolution (G.obj Y))

/-- Let $P_X\to X$, $P_Y\to Y$ and $Q^F_{F(X)},Q^F_{F(Y)}$ be projective resolutions
for an additive functor $F$ preserving homology and projectives. Augmented identity
maps $\psi^F_X,\phi^F_Y$ transport an augmented lift $a$ of $f:X\to Y$ to the literal
chain map $\phi^F_YF_*(a)\psi^F_X$, augmented over $F(f)$.

Source: derived here.
-/
def coefficientConjugateSourceHom
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φFY : ProjectiveResolution.Hom (F.mapProjectiveResolution PY) QFY (𝟙 (F.obj Y)))
    {f : X ⟶ Y} (a : ProjectiveResolution.Hom PX PY f) :
    ProjectiveResolution.Hom QFX QFY (F.map f) :=
  (ψFX.comp ((F.mapProjectiveResolutionHom a).comp φFY)).cast
    (by simp only [Category.id_comp, Category.comp_id])

/-- For projective comparison models of an additive homology- and projective-preserving
functor $F$, the transported augmented source map has the original components
$\phi^F_YF_*(a)\psi^F_X$ for the given augmented lift $a$ of $f:X\to Y$.

Source: derived here.
-/
@[simp] theorem coefficientConjugateSourceHom_hom
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φFY : ProjectiveResolution.Hom (F.mapProjectiveResolution PY) QFY (𝟙 (F.obj Y)))
    {f : X ⟶ Y} (a : ProjectiveResolution.Hom PX PY f) :
    (coefficientConjugateSourceHom PX PY QFX QFY ψFX φFY a).hom =
      ψFX.hom ≫ (F.mapHomologicalComplex (.down ℕ)).map a.hom ≫ φFY.hom := rfl

/-- For projective resolutions of $X,Y$ and their supplied $F,G$ models, let
$\kappa_X,\kappa_Y$ be the maps of $\tau:F\Rightarrow G$ transported through augmented
identity comparisons. Any augmented lifts $a_F,a_G$ of $F(f),G(f)$ satisfy
$\kappa_Ya_F\simeq a_G\kappa_X$ for a source map $f:X\to Y$.

Source: derived here.
-/
def coefficientConjugateFamilyNaturalityHomotopy
    (ψFX : ProjectiveResolution.Hom QFX (F.mapProjectiveResolution PX) (𝟙 (F.obj X)))
    (φGX : ProjectiveResolution.Hom (G.mapProjectiveResolution PX) QGX (𝟙 (G.obj X)))
    (ψFY : ProjectiveResolution.Hom QFY (F.mapProjectiveResolution PY) (𝟙 (F.obj Y)))
    (φGY : ProjectiveResolution.Hom (G.mapProjectiveResolution PY) QGY (𝟙 (G.obj Y)))
    (τ : F ⟶ G) {f : X ⟶ Y}
    (aF : ProjectiveResolution.Hom QFX QFY (F.map f))
    (aG : ProjectiveResolution.Hom QGX QGY (G.map f)) :
    Homotopy
      (aF.hom ≫ (coefficientConjugateHom PY QFY QGY ψFY φGY τ).hom)
      ((coefficientConjugateHom PX QFX QGX ψFX φGX τ).hom ≫ aG.hom) := by
  let κX := coefficientConjugateHom PX QFX QGX ψFX φGX τ
  let κY := coefficientConjugateHom PY QFY QGY ψFY φGY τ
  let left := aF.comp κY
  let right := (κX.comp aG).cast (τ.naturality f).symm
  exact liftHomotopy _ left.hom right.hom left.hom_comp_π right.hom_comp_π

section Families

variable (P : ∀ X : C, ProjectiveResolution X)
variable (QF QG : ∀ Z : D, ProjectiveResolution Z)
variable (ψF : ∀ X : C, ProjectiveResolution.Hom (QF (F.obj X))
  (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
variable (φG : ∀ X : C, ProjectiveResolution.Hom (G.mapProjectiveResolution (P X))
  (QG (G.obj X)) (𝟙 (G.obj X)))

/-- Given projective-resolution families $P,Q^F,Q^G$ and augmented identity maps
$\psi^F_X,\phi^G_X$, a transformation $\tau:F\Rightarrow G$ of additive homology- and
projective-preserving functors gives $K_\tau:\widehat Q^F F\Rightarrow\widehat Q^G G$
with component $q(\phi^G_X\tau_{P_X}\psi^F_X)$.

Source: derived here.
-/
def coefficientConjugateFamilyNatTrans (τ : F ⟶ G) :
    F ⋙ suppliedModels QF ⟶ G ⋙ suppliedModels QG where
  app X := (HomotopyCategory.quotient D _).map
    (coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X)) (ψF X) (φG X) τ).hom
  naturality {X Y} f := by
    let aF := liftHom (F.map f) (QF (F.obj X)) (QF (F.obj Y))
    let aG := liftHom (G.map f) (QG (G.obj X)) (QG (G.obj Y))
    let κX := coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X))
      (ψF X) (φG X) τ
    let κY := coefficientConjugateHom (P Y) (QF (F.obj Y)) (QG (G.obj Y))
      (ψF Y) (φG Y) τ
    let q := HomotopyCategory.quotient D (ComplexShape.down ℕ)
    change q.map aF.hom ≫ q.map κY.hom = q.map κX.hom ≫ q.map aG.hom
    calc
      _ = q.map (aF.hom ≫ κY.hom) := (q.map_comp _ _).symm
      _ = q.map (κX.hom ≫ aG.hom) := HomotopyCategory.eq_of_homotopy _ _
        (coefficientConjugateFamilyNaturalityHomotopy (P X) (P Y)
          (QF (F.obj X)) (QF (F.obj Y)) (QG (G.obj X)) (QG (G.obj Y))
          (ψF X) (φG X) (ψF Y) (φG Y) τ aF aG)
      _ = _ := q.map_comp _ _

/-- For supplied projective-resolution families and a coefficient transformation
$\tau:F\Rightarrow G$, every augmented lift $b:Q^F_{F(X)}\to Q^G_{G(X)}$ over $\tau_X$
represents the component $(K_\tau)_X$ of the transported family transformation.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_app_of_hom (τ : F ⟶ G) (X : C)
    (b : ProjectiveResolution.Hom (QF (F.obj X)) (QG (G.obj X)) (τ.app X)) :
    (coefficientConjugateFamilyNatTrans P QF QG ψF φG τ).app X =
      (HomotopyCategory.quotient D _).map b.hom := by
  let κ := coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X))
    (ψF X) (φG X) τ
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (τ.app X) κ.hom b.hom κ.hom_comp_π b.hom_comp_π)

/-- For supplied projective-resolution families and $\tau:F\Rightarrow G$, the
family coefficient transformation is independent of the chosen augmented maps
$\psi^F_X,\phi^G_X$ used to transport its original coefficient components.

Source: derived here.
-/
theorem coefficientConjugateFamilyNatTrans_independent
    (ψF' : ∀ X : C, ProjectiveResolution.Hom (QF (F.obj X))
      (F.mapProjectiveResolution (P X)) (𝟙 (F.obj X)))
    (φG' : ∀ X : C, ProjectiveResolution.Hom (G.mapProjectiveResolution (P X))
      (QG (G.obj X)) (𝟙 (G.obj X))) (τ : F ⟶ G) :
    coefficientConjugateFamilyNatTrans P QF QG ψF φG τ =
      coefficientConjugateFamilyNatTrans P QF QG ψF' φG' τ := by
  ext X
  rw [coefficientConjugateFamilyNatTrans_app_of_hom P QF QG ψF φG τ X
    (coefficientConjugateHom (P X) (QF (F.obj X)) (QG (G.obj X)) (ψF' X) (φG' X) τ)]
  rfl

end Families

end CategoryTheory.ProjectiveResolution
