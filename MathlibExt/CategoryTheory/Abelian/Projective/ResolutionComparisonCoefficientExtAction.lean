/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonNaturalityHomotopy
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientExtNaturality

/-!
# Coefficient transformations under changes of resolution models

Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation
of additive functors preserving homology and projectives between abelian categories.
Choose projective resolutions $Q_F\to F(X)$ and $Q_G\to G(X)$, together with augmented
identity comparisons $\phi_F:F(P)\to Q_F$, $\psi_F:Q_F\to F(P)$ and
$\phi_G:G(P)\to Q_G$. The transported coefficient map is
$\kappa=\phi_G\tau_P\psi_F:Q_F\to Q_G$.

Its augmentation is $\tau_X$, and it is homotopic to every augmented lift of $\tau_X$
between these two supplied models. When $F,G$ are exact, its source Ext action on
$G_*\xi$ equals the target action of $\tau_Y$ on $F_*\xi$. Thus the coefficient
naturality square retains the original transformation under a change of resolutions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X Y : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions and
$\tau:F\Rightarrow G$ a transformation of additive functors preserving homology and
projectives. Given augmented identity comparisons $\phi_F,\psi_F,\phi_G$, the transport
$\phi_G\tau_P\psi_F$ is homotopic to any augmented lift $b:Q_F\to Q_G$ of $\tau_X$.

Source: derived here.
-/
def comparisonCoefficientOriginalLiftHomotopy
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (b : ProjectiveResolution.Hom QF QG (τ.app X)) :
    Homotopy (ψF.hom ≫ (τ.mapProjectiveResolution P).hom ≫ φG.hom) b.hom :=
  comparisonNaturalityConjugateHomotopy (F.mapProjectiveResolution P) QF
    (G.mapProjectiveResolution P) QG φF ψF φG (τ.mapProjectiveResolution P) b

/-- For projective resolutions $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$, an additive
coefficient transformation $\tau:F\Rightarrow G$ and augmented identity comparisons,
the class of $\phi_G\tau_P\psi_F$ equals the class of the projective lift of $\tau_X$.

Source: derived here.
-/
theorem comparisonCoefficientOriginalLift_quotient
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    (HomotopyCategory.quotient D _).map
        (ψF.hom ≫ (τ.mapProjectiveResolution P).hom ≫ φG.hom) =
      (HomotopyCategory.quotient D _).map (lift (τ.app X) QF QG) :=
  HomotopyCategory.eq_of_homotopy _ _
    (comparisonCoefficientOriginalLiftHomotopy P QF QG φF ψF φG τ (liftHom (τ.app X) QF QG))

variable [HasExt.{w} C] [HasExt.{w'} D]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions and
$\tau:F\Rightarrow G$ a transformation of additive exact functors preserving projectives.
For augmented identity comparisons and $\kappa=\phi_G\tau_P\psi_F$, every
$\xi\in\operatorname{Ext}^n(X,Y)$ satisfies $\kappa^*(G_*\xi)=(\tau_Y)_*(F_*\xi)$.

Source: derived here.
-/
theorem comparisonCoefficientOriginalLift_chainExtAction
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction QF QG (ψF.hom ≫ (τ.mapProjectiveResolution P).hom ≫ φG.hom)
        (G.obj Y) n (ξ.mapExactFunctor G) =
      (ξ.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  calc
    _ = chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (τ.mapProjectiveResolution P).hom (G.obj Y) n (ξ.mapExactFunctor G) :=
      comparisonNaturalityConjugate_chainExtAction (F.mapProjectiveResolution P) QF
        (G.mapProjectiveResolution P) QG φF ψF φG (τ.mapProjectiveResolution P)
        (liftHom (τ.app X) QF QG) n (ξ.mapExactFunctor G)
    _ = _ := coefficientNatTrans_chainExtAction P τ n ξ

end CategoryTheory.ProjectiveResolution
