/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientConjugateNaturality

/-!
# Powers in transported coefficient naturality

Let $P\to X$ be a projective resolution, $F,G$ additive functors preserving homology
and projectives between abelian categories, and $Q_F,Q_G$ supplied resolution models
with augmented comparison maps in both directions. For $\tau:F\Rightarrow G$, put
$\kappa=\phi_G\tau_P\psi_F$ and $V_H(u)=\phi_HH_*(u)\psi_H$.

For every natural $k$, the literal powers satisfy
$\kappa V_F(u)^k\simeq V_G(u)^k\kappa$. The homotopy retains the product corrections
from both comparison equivalences. Passing to homotopy classes gives a commuting
power square between the two actual supplied models.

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
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))

/-- For a projective resolution $P\to X$, additive coefficient functors $F,G$
preserving homology and projectives, and augmented comparison models $Q_F,Q_G$, let
$V_H(u)=\phi_HH_*(u)\psi_H$ and $\kappa=\phi_G\tau_P\psi_F$ for $\tau:F\Rightarrow G$.
Every natural power has a chain homotopy $\kappa V_F(u)^k\simeq V_G(u)^k\kappa$.

Source: derived here.
-/
def coefficientConjugatePowerNaturalityHomotopy
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) (k : ℕ) :
    Homotopy
      (((comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
          ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom ≫
        (coefficientConjugateHom P QF QG ψF φG τ).hom)
      ((coefficientConjugateHom P QF QG ψF φG τ).hom ≫
        ((comparisonConjugateEndOfHoms (G.mapProjectiveResolution P) QG φG ψG
          ((G.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom) := by
  let κ := coefficientConjugateHom P QF QG ψF φG τ
  have hF := comparisonConjugateEndOfHoms_powHomotopy (F.mapProjectiveResolution P) QF
    φF ψF ((F.mapHomologicalComplex (.down ℕ)).mapEnd u) k
  have hG := comparisonConjugateEndOfHoms_powHomotopy (G.mapProjectiveResolution P) QG
    φG ψG ((G.mapHomologicalComplex (.down ℕ)).mapEnd u) k
  have h : Homotopy
      ((comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
          (((F.mapHomologicalComplex (.down ℕ)).mapEnd u) ^ k)).asHom ≫ κ.hom)
      (κ.hom ≫ (comparisonConjugateEndOfHoms (G.mapProjectiveResolution P) QG φG ψG
          (((G.mapHomologicalComplex (.down ℕ)).mapEnd u) ^ k)).asHom) := by
    simpa only [mappedComparisonConjugateEndHom_hom, map_pow] using
      coefficientConjugateNaturalityHomotopy P QF QG φF ψF φG ψG τ (u ^ k)
  exact (hF.symm.compRight κ.hom).trans (h.trans (hG.compLeft κ.hom))

/-- Let $P\to X$ be a projective resolution with comparison models $Q_F\to F(X)$
and $Q_G\to G(X)$ under additive functors preserving homology and projectives. Put
$V_H(u)=\phi_HH_*(u)\psi_H$ and $\kappa=\phi_G\tau_P\psi_F$ for $\tau:F\Rightarrow G$.
In homotopy
classes, $q(\kappa V_F(u)^k)=q(V_G(u)^k\kappa)$ for every natural $k$.

Source: derived here.
-/
theorem coefficientConjugatePowerNaturality_quotient
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) (k : ℕ) :
    (HomotopyCategory.quotient D _).map
        (((comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
            ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom ≫
          (coefficientConjugateHom P QF QG ψF φG τ).hom) =
      (HomotopyCategory.quotient D _).map
        ((coefficientConjugateHom P QF QG ψF φG τ).hom ≫
          ((comparisonConjugateEndOfHoms (G.mapProjectiveResolution P) QG φG ψG
            ((G.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom) :=
  HomotopyCategory.eq_of_homotopy _ _
    (coefficientConjugatePowerNaturalityHomotopy P QF QG φF ψF φG ψG τ u k)

end CategoryTheory.ProjectiveResolution
