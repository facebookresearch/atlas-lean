/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import
  MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientConjugatePowerNaturality

/-!
# Graded Ext intertwining for transported coefficients

Let $P\to X$ be a projective resolution and $Q_F\to F(X)$, $Q_G\to G(X)$ supplied
models for additive functors preserving homology and projectives between abelian
categories. For a coefficient transformation $\tau:F\Rightarrow G$, put
$\kappa=\phi_G\tau_P\psi_F$ and $V_H(u)=\phi_HH_*(u)\psi_H$.

The coefficient map induces $\kappa^*:\operatorname{Ext}^n(G(X),M)\to
\operatorname{Ext}^n(F(X),M)$. The actual chain homotopy for
$\kappa V_F(u)^k$ and $V_G(u)^k\kappa$ gives the graded intertwining equation
$(V_F(u)^k)^*\kappa^*=\kappa^*(V_G(u)^k)^*$ in every target and degree.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))
variable {M : D}

/-- Let $P\to X$ and $Q_F,Q_G$ be projective comparison models for additive functors
$F,G$ preserving homology and projectives. For $\tau:F\Rightarrow G$ and transported
maps $\kappa=\phi_G\tau_P\psi_F$, $V_H(u)=\phi_HH_*(u)\psi_H$, source Ext actions
satisfy $V_F(u)^*\kappa^*\xi=\kappa^*V_G(u)^*\xi$ for every
$\xi\in\operatorname{Ext}^n(G(X),M)$.

Source: derived here.
-/
theorem coefficientConjugateNaturality_chainExtAction
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) (n : ℕ) (ξ : Ext.{w} (G.obj X) M n) :
    chainExtAction QF QF (mappedComparisonConjugateEndHom P QF φF ψF u).hom M n
        (chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom M n ξ) =
      chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom M n
        (chainExtAction QG QG (mappedComparisonConjugateEndHom P QG φG ψG u).hom M n ξ) := by
  rw [← chainExtAction_comp, ← chainExtAction_comp]
  exact chainExtAction_homotopy QF QG
    (coefficientConjugateNaturalityHomotopy P QF QG φF ψF φG ψG τ u) n ξ

/-- For projective comparison models $Q_F,Q_G$ of a resolution $P\to X$ under
additive homology- and projective-preserving functors, set
$V_H(u)=\phi_HH_*(u)\psi_H$ and $\kappa=\phi_G\tau_P\psi_F$ for $\tau:F\Rightarrow G$.
Every natural power satisfies $(V_F(u)^k)^*\kappa^*\xi=\kappa^*(V_G(u)^k)^*\xi$
for every $\xi\in\operatorname{Ext}^n(G(X),M)$.

Source: derived here.
-/
theorem coefficientConjugatePowerNaturality_chainExtAction
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) (k n : ℕ) (ξ : Ext.{w} (G.obj X) M n) :
    chainExtAction QF QF
        ((comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
          ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom M n
        (chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom M n ξ) =
      chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom M n
        (chainExtAction QG QG
          ((comparisonConjugateEndOfHoms (G.mapProjectiveResolution P) QG φG ψG
            ((G.mapHomologicalComplex (.down ℕ)).mapEnd u)) ^ k).asHom M n ξ) := by
  rw [← chainExtAction_comp, ← chainExtAction_comp]
  exact chainExtAction_homotopy QF QG
    (coefficientConjugatePowerNaturalityHomotopy P QF QG φF ψF φG ψG τ u k) n ξ

end CategoryTheory.ProjectiveResolution
