/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.MapTargetSemilinear
public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtTargetLinear
public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtFunctorComposition

/-!
# Simultaneous source and target coefficient transport

Let $F:\mathcal C_0\to\mathcal C$, $H:\mathcal C\to\mathcal D$ be additive functors
preserving homology and projectives between abelian categories, with $H$ exact.
Actual augmented projective comparisons give source-coefficient operators linear over
the original target endomorphism ring.

The original target-semilinear Ext map of $H$ intertwines these source operators with
the operators of $HF$. It simultaneously sends target scalars to their actual ring
images. Arbitrary right Yoneda factors are retained with all original comparison maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w w' u₀ v₀ u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀]
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
variable {F : C₀ ⥤ C} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable (H : C ⥤ D) [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable {X : C₀} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))
variable {M N : C}

/-- **The original source-operator transport.**
Let $F:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$ and $Q\to F(X)$ with given augmented projective comparison maps.
For an exact additive
projective-preserving functor $H$ and actual supplied coefficient models, its
target-semilinear Ext map intertwines the original source operator of $a$ with
the source operator of the actual whiskered coefficient endomorphism $H(a)$.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinear_mapSemilinear (a : (End F)ᵐᵒᵖ)
    (n : ℕ) (ξ : Ext.{w} (F.obj X) M n) :
    H.mapExtTargetSemilinear (F.obj X) M n (coefficientSourceExtTargetLinear P Q ψ φ M n a ξ) =
      coefficientSourceExtTargetLinear P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ) (coefficientCompositeForwardHom H P Q φ)
        (H.obj M) n (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
        (H.mapExtTargetSemilinear (F.obj X) M n ξ) :=
  coefficientSourceExtAction_mapExactFunctor H P Q ψ φ a n ξ

/-- **Simultaneous commuting scalar transport.**
Let $F:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$ and $Q\to F(X)$ with given augmented projective comparison maps.
For actual supplied projective
models, an exact additive projective-preserving functor $H$, a source coefficient
$a$ and a target endomorphism $b$, the original Ext map retains both actions and
sends $b$ to its original target endomorphism-ring image under $H$.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinear_mapSemilinear_smul (a : (End F)ᵐᵒᵖ)
    (n : ℕ) (b : End M) (ξ : Ext.{w} (F.obj X) M n) :
    H.mapExtTargetSemilinear (F.obj X) M n
        (b • coefficientSourceExtTargetLinear P Q ψ φ M n a ξ) =
      H.mapEndRingHom M b •
        coefficientSourceExtTargetLinear P (H.mapProjectiveResolution Q)
          (coefficientCompositeReverseHom H P Q ψ) (coefficientCompositeForwardHom H P Q φ)
          (H.obj M) n (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
          (H.mapExtTargetSemilinear (F.obj X) M n ξ) := by
  rw [LinearMap.map_smulₛₗ, coefficientSourceExtTargetLinear_mapSemilinear]

/-- **Right Yoneda factors under simultaneous transport.**
Let $F:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$ and $Q\to F(X)$ with given augmented projective comparison maps.
For actual projective
coefficient models and an exact additive projective-preserving functor $H$, its
target-semilinear Ext map retains the source operator and every compatible right factor.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinear_mapSemilinear_product (a : (End F)ᵐᵒᵖ)
    (p q t : ℕ) (h : p + q = t) (ξ : Ext.{w} (F.obj X) M p) (β : Ext.{w} M N q) :
    H.mapExtTargetSemilinear (F.obj X) N t
        (coefficientSourceExtTargetLinear P Q ψ φ N t a (ξ.comp β h)) =
      (coefficientSourceExtTargetLinear P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ) (coefficientCompositeForwardHom H P Q φ)
        (H.obj M) p (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
        (H.mapExtTargetSemilinear (F.obj X) M p ξ)).comp
        (H.mapExtTargetSemilinear M N q β) h :=
  coefficientSourceExtAction_map_product H P Q ψ φ a p q t h ξ β

end CategoryTheory.ProjectiveResolution
