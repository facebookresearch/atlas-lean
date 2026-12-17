/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.MapTargetSemilinear
public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtTargetLinear
public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtFunctorTransport

/-!
# Semilinear transport of actual target-linear coefficient comparisons

For additive homology- and projective-preserving coefficient functors $F,G$, a
coefficient isomorphism $e:F\cong G$ and given augmented projective models, the original
Ext comparison is linear over the target endomorphism ring. An exact additive
projective-preserving functor $H$ maps this comparison to the comparison of $H(e)$.

Its original target-semilinear Ext map intertwines both given comparison directions.
The target endomorphism scalars are mapped by the original ring map of $H$, including
all compositions with either direction of the linear comparison.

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
variable {F G : C₀ ⥤ C} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable (H : C ⥤ D) [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable {X : C₀} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))
variable (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
variable (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
variable (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
variable (M : C) (n : ℕ)

/-- **The forward target-semilinear comparison square.**
Let $F,G:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with given augmented comparisons.
For actual supplied
projective models, $e:F\cong G$ and an exact additive projective-preserving functor $H$,
its original Ext map retains the target-linear equivalence and every original forward
comparison representative, with the coefficient isomorphism whiskered by $H$.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_mapSemilinear (e : F ≅ G)
    (ξ : Ext.{w} (G.obj X) M n) :
    H.mapExtTargetSemilinear (F.obj X) M n
        (coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e ξ) =
      coefficientNatIsoExtTargetLinearEquiv P (H.mapProjectiveResolution QF)
        (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) n (Functor.isoWhiskerRight e H) (H.mapExtTargetSemilinear (G.obj X) M n ξ) :=
  coefficientNatIsoExtEquiv_mapExactFunctor H P QF QG ψF φF ψG φG e n ξ

/-- **The original reverse comparison square.**
Let $F,G:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with given augmented comparisons.
For actual supplied projective
models, an exact additive projective-preserving functor $H$ also retains the inverse
target-linear Ext comparison of $e:F\cong G$ under its original semilinear Ext map.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_symm_mapSemilinear (e : F ≅ G)
    (ξ : Ext.{w} (F.obj X) M n) :
    H.mapExtTargetSemilinear (G.obj X) M n
        ((coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e).symm ξ) =
      (coefficientNatIsoExtTargetLinearEquiv P (H.mapProjectiveResolution QF)
        (H.mapProjectiveResolution QG)
        (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
        (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
        (H.obj M) n (Functor.isoWhiskerRight e H)).symm
        (H.mapExtTargetSemilinear (F.obj X) M n ξ) :=
  coefficientNatIsoExtEquiv_symm_mapExactFunctor H P QF QG ψF φF ψG φG e n ξ

/-- **Target scalars in the original forward square.**
Let $F,G:\mathcal C_0\to\mathcal C$ and $H:\mathcal C\to\mathcal D$ be additive,
homology- and projective-preserving functors between abelian categories, with $H$ exact.
Use $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ with given augmented comparisons.
For actual supplied models
and an exact additive projective-preserving functor $H$, the comparison square maps
a target scalar $b$ to its original endomorphism-ring image under $H$.

Source: derived here.
-/
theorem coefficientNatIsoExtTargetLinearEquiv_mapSemilinear_smul (e : F ≅ G)
    (b : End M) (ξ : Ext.{w} (G.obj X) M n) :
    H.mapExtTargetSemilinear (F.obj X) M n
        (b • coefficientNatIsoExtTargetLinearEquiv P QF QG ψF φF ψG φG M n e ξ) =
      H.mapEndRingHom M b •
        coefficientNatIsoExtTargetLinearEquiv P (H.mapProjectiveResolution QF)
          (H.mapProjectiveResolution QG)
          (coefficientCompositeReverseHom H P QF ψF) (coefficientCompositeForwardHom H P QF φF)
          (coefficientCompositeReverseHom H P QG ψG) (coefficientCompositeForwardHom H P QG φG)
          (H.obj M) n (Functor.isoWhiskerRight e H)
          (H.mapExtTargetSemilinear (G.obj X) M n ξ) := by
  rw [LinearMap.map_smulₛₗ, coefficientNatIsoExtTargetLinearEquiv_mapSemilinear]

end CategoryTheory.ProjectiveResolution
