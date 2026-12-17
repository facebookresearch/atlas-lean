/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import MathlibExt.CategoryTheory.Preadditive.FunctorEndCompTriple
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Semilinearity of exact Ext transport over target endomorphisms

Let $F:\mathcal C\to\mathcal D$ be an additive exact functor between abelian categories.
The existing ring map $\operatorname{End}(Y)\to\operatorname{End}(F(Y))$ sends a target
endomorphism to its original image under $F$. The original exact-functor map on Ext is
semilinear over this ring map, without any faithfulness or projective-preservation
hypothesis.

Identity and composition retain the original exact Ext maps. The same semilinear map
preserves right Yoneda factors, including their target endomorphism actions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w w' w'' u v u' v' u'' v''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The actual target-semilinear Ext map.** For an additive exact functor $F$ and
objects $X,Y$ in an abelian category, the original map on $\operatorname{Ext}^n(X,Y)$
is semilinear over the original endomorphism-ring map $b\mapsto F(b)$.

Source: derived here.
-/
def mapExtTargetSemilinear (X Y : C) (n : ℕ) :
    Ext.{w} X Y n →ₛₗ[F.mapEndRingHom Y] Ext.{w'} (F.obj X) (F.obj Y) n where
  __ := F.mapExtAddHom X Y n
  map_smul' b ξ := by
    change (b • ξ).mapExactFunctor F = F.mapEndRingHom Y b • ξ.mapExactFunctor F
    rw [Ext.smul_end_def, Ext.smul_end_def, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Functor.mapEndRingHom_asHom]

/-- **The original exact Ext value.** The target-semilinear map of an additive exact
functor has precisely the existing exact-functor image as its value on every Ext class.

Source: derived here.
-/
@[simp] theorem mapExtTargetSemilinear_apply {X Y : C} {n : ℕ} (ξ : Ext.{w} X Y n) :
    F.mapExtTargetSemilinear X Y n ξ = ξ.mapExactFunctor F := rfl

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Original coefficient composition.** For additive exact functors $F,G$, the
target-semilinear map of $GF$ has the same values as successive transport, with the
original endomorphism-ring maps composed.

Source: derived here.
-/
theorem mapExtTargetSemilinear_comp {X Y : C} {n : ℕ} (ξ : Ext.{w} X Y n) :
    (F ⋙ G).mapExtTargetSemilinear X Y n ξ =
      G.mapExtTargetSemilinear (F.obj X) (F.obj Y) n (F.mapExtTargetSemilinear X Y n ξ) :=
  Ext.comp_mapExactFunctor ξ F G

/-- **Composition as actual semilinear maps.** For additive exact functors $F,G$,
their computed original endomorphism-ring composition constraint identifies the
semilinear map of $GF$ with the composite of the original semilinear Ext maps.

Source: derived here.
-/
theorem mapExtTargetSemilinear_comp_linear (X Y : C) (n : ℕ) :
    letI := F.mapEndRingHomCompTriple G Y
    (F ⋙ G).mapExtTargetSemilinear X Y n =
      (G.mapExtTargetSemilinear (F.obj X) (F.obj Y) n).comp
        (F.mapExtTargetSemilinear X Y n) := by
  letI := F.mapEndRingHomCompTriple G Y
  ext ξ
  exact Ext.comp_mapExactFunctor ξ F G

/-- **Target actions under composed coefficient transport.** For additive exact
functors $F,G$, a target endomorphism $b$ acts after transport by its original successive
ring image $G(F(b))$, on the same transported Ext class.

Source: derived here.
-/
theorem mapExtTargetSemilinear_comp_smul {X Y : C} {n : ℕ} (b : End Y)
    (ξ : Ext.{w} X Y n) :
    (F ⋙ G).mapExtTargetSemilinear X Y n (b • ξ) =
      G.mapEndRingHom (F.obj Y) (F.mapEndRingHom Y b) •
        G.mapExtTargetSemilinear (F.obj X) (F.obj Y) n (F.mapExtTargetSemilinear X Y n ξ) := by
  rw [mapExtTargetSemilinear_comp, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]

/-- **Yoneda products in the target-semilinear map.** An additive exact functor
retains the original Yoneda product in arbitrary compatible Ext degrees.

Source: derived here.
-/
theorem mapExtTargetSemilinear_product {X Y Z : C} {p q t : ℕ}
    (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) (h : p + q = t) :
    F.mapExtTargetSemilinear X Z t (α.comp β h) =
      (F.mapExtTargetSemilinear X Y p α).comp (F.mapExtTargetSemilinear Y Z q β) h := by
  simpa only [mapExtTargetSemilinear_apply] using
    (Ext.mapExactFunctor_comp (F := F) α β h)

/-- **Target-linear right Yoneda factors.** For an additive exact functor $F$, the
original right factor may first be acted on by any target endomorphism $b\in\operatorname{End}(Z)$.
Its transported product is acted on by the actual ring image $F(b)$.

Source: derived here.
-/
theorem mapExtTargetSemilinear_product_smul {X Y Z : C} {p q t : ℕ}
    (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) (h : p + q = t) (b : End Z) :
    F.mapExtTargetSemilinear X Z t (α.comp (b • β) h) =
      F.mapEndRingHom Z b •
        (F.mapExtTargetSemilinear X Y p α).comp (F.mapExtTargetSemilinear Y Z q β) h := by
  rw [Ext.comp_end_smul, LinearMap.map_smulₛₗ, mapExtTargetSemilinear_product]

end CategoryTheory.Functor
