/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Natural coefficient transformations on Ext

Let $F,G:\mathcal C\to\mathcal D$ be additive exact functors between abelian categories which
preserve projective objects, and let $\tau:F\Rightarrow G$. For a projective resolution
$P_\bullet\to X$, the induced chain map $\tau_P:F(P)\to G(P)$ is compatible with the
augmentation. For $\alpha\in\operatorname{Ext}_{\mathcal C}^n(X,Y)$, its action is
$(\tau_X)^*(G_*\alpha)=(\tau_Y)_*(F_*\alpha)$. This equation is compatible with coefficient
morphisms and Yoneda products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w'} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {X Y Z : C} (P : ProjectiveResolution X)

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. For additive exact functors preserving projectives
and $\tau:F\Rightarrow G$, the induced resolution map acts by
$(\tau_X)^*(G_*\alpha)=(\tau_Y)_*(F_*\alpha)$ on every $\alpha\in\operatorname{Ext}^n(X,Y)$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction (τ : F ⟶ G) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) n (α.mapExactFunctor G) =
      (α.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  exact (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. For $\alpha\in\operatorname{Ext}^n(X,Y)$ and
$f:Y\to Z$, the equality after target transport is
$(\tau_X)^*G_*(f_*\alpha)=(\tau_Z)_*F_*(f_*\alpha)$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction_coefficient (τ : F ⟶ G) (n : ℕ)
    (α : Ext.{w} X Y n) (f : Y ⟶ Z) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Z) n
        ((α.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor G) =
      ((α.mapExactFunctor F).comp (Ext.mk₀ (F.map f)) (add_zero n)).comp
        (Ext.mk₀ (τ.app Z)) (add_zero n) := by
  rw [coefficientNatTrans_chainExtAction, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. For $\alpha\in\operatorname{Ext}^p(X,Y)$ and
$\beta\in\operatorname{Ext}^q(Y,Z)$, the resolution map induced by $\tau$ acts by
$(\tau_X)^*G_*(\beta\circ\alpha)=(\tau_Z)_*F_*(\beta\circ\alpha)$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction_product (τ : F ⟶ G)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Z) t
        ((α.comp β h).mapExactFunctor G) =
      ((α.mapExactFunctor F).comp (β.mapExactFunctor F) h).comp
        (Ext.mk₀ (τ.app Z)) (add_zero t) := by
  rw [coefficientNatTrans_chainExtAction, Ext.mapExactFunctor_comp]

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. For an object map $f:X\to Y$, the degree-zero
coefficient action sends $G(f)$ to $\tau_YF(f)=G(f)\tau_X$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction_mk₀ (τ : F ⟶ G) (f : X ⟶ Y) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) 0 (Ext.mk₀ (G.map f)) =
      Ext.mk₀ (F.map f ≫ τ.app Y) := by
  have h := coefficientNatTrans_chainExtAction P τ 0 (Ext.mk₀ f)
  simpa only [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀] using h

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. Every augmented comparison $F(P)\to G(P)$ over
$\tau_X$ induces the same Ext map $(\tau_X)^*(G_*\alpha)=(\tau_Y)_*(F_*\alpha)$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction_of_hom (τ : F ⟶ G)
    (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P)
      (G.mapProjectiveResolution P) (τ.app X)) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        φ.hom (G.obj Y) n (α.mapExactFunctor G) =
      (α.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  exact (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

end CategoryTheory.ProjectiveResolution
