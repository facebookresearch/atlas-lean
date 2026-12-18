/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialCRT
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientMaps

/-!
# Naturality of Chinese remainder decompositions of coefficient Ext

For an arbitrary functor $F:C\to D$, a coefficient map
$\theta:A\to\operatorname{End}(F)$ and coprime integer polynomials $p,q$, the
actual Chinese remainder and primary-kernel decompositions commute with the
original Ext source maps. They also commute with target maps intertwining the
given target endomorphisms. The required operator identities are the existing
source and target polynomial naturality laws.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)

/-- **Chinese remainder commutes with the original source map.** For arbitrary
$F$, $\theta$, a source morphism $f:X'\to X$, $b\in\operatorname{End}(Y)$ and
coprime $p,q\in\mathbb Z[T]$, the actual quotient source map followed by the
Chinese remainder Iso equals the two original factor source maps.

Source: derived here.
-/
theorem coefficientExtPolynomialCRT_source {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialQuotient θ X Y n b (p * q)) :
    (F.coefficientExtPolynomialCRTIso θ X' Y n b p q h).hom
        (F.coefficientExtPolynomialQuotientSourceMap θ f Y n b (p * q) ξ) =
      (F.coefficientExtPolynomialQuotientSourceMap θ f Y n b p
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).1,
        F.coefficientExtPolynomialQuotientSourceMap θ f Y n b q
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).2) := by
  exact LinearMap.CoprimeOperators.quotientEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    (F.coefficientExtPolynomialLinearRingHom θ X' Y n b)
    (F.coefficientExtSourceMap θ n f Y).hom
    (fun r ζ => F.coefficientExtPolynomialRingHom_source θ f Y n b r ζ) p q h ξ

/-- **The primary-kernel equivalence commutes with the original source map.**
For arbitrary $F$, $\theta$, $f:X'\to X$, $b\in\operatorname{End}(Y)$ and coprime
$p,q$, decomposing an actual source-transported product-kernel element equals
transporting both original primary-kernel components.

Source: derived here.
-/
theorem coefficientExtPolynomialPrimary_source {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b (p * q)) :
    F.coefficientExtPolynomialPrimaryKernelEquiv θ X' Y n b p q h
        (F.coefficientExtPolynomialKernelSourceMap θ Y n f b (p * q) ξ) =
      (F.coefficientExtPolynomialKernelSourceMap θ Y n f b p
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).1,
        F.coefficientExtPolynomialKernelSourceMap θ Y n f b q
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).2) := by
  exact LinearMap.CoprimeOperators.kernelEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    (F.coefficientExtPolynomialLinearRingHom θ X' Y n b)
    (F.coefficientExtSourceMap θ n f Y).hom
    (fun r ζ => F.coefficientExtPolynomialRingHom_source θ f Y n b r ζ) p q h ξ

/-- **Chinese remainder commutes with an actual target intertwiner.** For
arbitrary $F$, $\theta$ and $f:Y\to Z$ with $bf=fc$, the original quotient
target map between the operators $b$ and $c$ commutes with the Chinese
remainder Isos for coprime $p,q$ in every Ext degree.

Source: derived here.
-/
theorem coefficientExtPolynomialCRT_target (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialQuotient θ X Y n b (p * q)) :
    (F.coefficientExtPolynomialCRTIso θ X Z n c p q h).hom
        (F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf (p * q) ξ) =
      (F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).1,
        F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf q
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).2) := by
  exact LinearMap.CoprimeOperators.quotientEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    (F.coefficientExtPolynomialLinearRingHom θ X Z n c)
    ((F.coefficientExtTargetFunctor θ X n).map f).hom
    (fun r ζ => F.coefficientExtPolynomialRingHom_target_apply θ X n b c f hf r ζ)
    p q h ξ

/-- **The primary-kernel equivalence commutes with an actual target
intertwiner.** For arbitrary $F$, $\theta$ and $f:Y\to Z$ with $bf=fc$, the
computed maps of polynomial kernels commute with both primary components for
coprime $p,q$ in every original Ext degree.

Source: derived here.
-/
theorem coefficientExtPolynomialPrimary_target (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b (p * q)) :
    F.coefficientExtPolynomialPrimaryKernelEquiv θ X Z n c p q h
        (F.coefficientExtPolynomialKernelTargetMap θ X n b c f hf (p * q) ξ) =
      (F.coefficientExtPolynomialKernelTargetMap θ X n b c f hf p
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).1,
        F.coefficientExtPolynomialKernelTargetMap θ X n b c f hf q
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).2) := by
  exact LinearMap.CoprimeOperators.kernelEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    (F.coefficientExtPolynomialLinearRingHom θ X Z n c)
    ((F.coefficientExtTargetFunctor θ X n).map f).hom
    (fun r ζ => F.coefficientExtPolynomialRingHom_target_apply θ X n b c f hf r ζ)
    p q h ξ

end CategoryTheory.Functor
