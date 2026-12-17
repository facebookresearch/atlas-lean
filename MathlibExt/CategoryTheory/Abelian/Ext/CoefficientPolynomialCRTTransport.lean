/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialCRT
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernelExactTarget

/-!
# Exact-target and connecting transport of primary Ext decompositions

For an arbitrary source functor $F:C\to D$ and a coefficient action $\theta$,
the genuine Ext map of an exact additive target functor commutes with the
original Chinese remainder and primary-kernel decompositions. So do connecting
maps of an actual short exact sequence endowed with an endomorphism. The
source functor remains arbitrary throughout.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u'' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)

section ExactTarget

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **The Chinese remainder Iso commutes with the actual exact-target Ext
map.** For arbitrary $F$, $\theta$, an exact additive target functor $H$, an
original target endomorphism $b$ and coprime $p,q\in\mathbb Z[T]$, the genuine
quotient map under $H$ commutes with both original factor quotient readings.

Source: derived here.
-/
theorem coefficientExtPolynomialCRT_exactTarget (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialQuotient θ X Y n b (p * q)) :
    ((F ⋙ H).coefficientExtPolynomialCRTIso (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p q h).hom
        (F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b (p * q) ξ) =
      (F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b p
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).1,
        F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b q
          ((F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom ξ).2) := by
  exact LinearMap.CoprimeOperators.quotientEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    ((F ⋙ H).coefficientExtPolynomialLinearRingHom (F.coefficientExtExactTargetRing θ H)
      X (H.obj Y) n (H.mapEndRingHom Y b))
    (F.coefficientExtExactTargetMap θ H X Y n).hom
    (fun r ζ => ConcreteCategory.congr_hom
      (F.coefficientExtPolynomialRingHom_exactTarget θ H X Y n b r) ζ) p q h ξ

/-- **Primary Ext kernels commute with the actual exact-target map.** For
arbitrary $F$, $\theta$, exact additive $H$, an original $b$ and coprime $p,q$,
the computed exact-target kernel maps preserve the canonical pair of original
primary-kernel components in every degree.

Source: derived here.
-/
theorem coefficientExtPolynomialPrimary_exactTarget (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b (p * q)) :
    (F ⋙ H).coefficientExtPolynomialPrimaryKernelEquiv (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p q h
        (F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b (p * q) ξ) =
      (F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b p
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).1,
        F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b q
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h ξ).2) := by
  exact LinearMap.CoprimeOperators.kernelEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b)
    ((F ⋙ H).coefficientExtPolynomialLinearRingHom (F.coefficientExtExactTargetRing θ H)
      X (H.obj Y) n (H.mapEndRingHom Y b))
    (F.coefficientExtExactTargetMap θ H X Y n).hom
    (fun r ζ => ConcreteCategory.congr_hom
      (F.coefficientExtPolynomialRingHom_exactTarget θ H X Y n b r) ζ) p q h ξ

end ExactTarget

section Connecting

variable (X : C) {S : ShortComplex D} (hS : S.ShortExact) (φ : S ⟶ S)

/-- **Chinese remainder commutes with the original connecting class.** For
arbitrary $F$, $\theta$, an actual short exact $S$, its endomorphism $\phi$,
$n+1=m$ and coprime $p,q$, the connecting map between the product-polynomial
quotients agrees with the pair of connecting maps on the original factors.

Source: derived here.
-/
theorem coefficientExtPolynomialCRT_connecting (n m : ℕ) (hnm : n + 1 = m)
    (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialQuotient θ X S.X₃ n (End.of φ.τ₃) (p * q)) :
    (F.coefficientExtPolynomialCRTIso θ X S.X₁ m (End.of φ.τ₁) p q h).hom
        (F.coefficientExtPolynomialQuotientConnecting θ X hS φ n m hnm (p * q) ξ) =
      (F.coefficientExtPolynomialQuotientConnecting θ X hS φ n m hnm p
          ((F.coefficientExtPolynomialCRTIso θ X S.X₃ n (End.of φ.τ₃) p q h).hom ξ).1,
        F.coefficientExtPolynomialQuotientConnecting θ X hS φ n m hnm q
          ((F.coefficientExtPolynomialCRTIso θ X S.X₃ n (End.of φ.τ₃) p q h).hom ξ).2) := by
  exact LinearMap.CoprimeOperators.quotientEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X S.X₃ n (End.of φ.τ₃))
    (F.coefficientExtPolynomialLinearRingHom θ X S.X₁ m (End.of φ.τ₁))
    (F.coefficientExtConnecting θ X hS n m hnm).hom
    (fun r ζ => F.coefficientExtConnecting_polynomial_apply θ X hS φ n m hnm r ζ)
    p q h ξ

/-- **Primary kernels preserve the original connecting transport.** For
arbitrary $F$, $\theta$, an actual short exact $S$ with endomorphism $\phi$,
$n+1=m$ and coprime $p,q$, decomposing a transported product-kernel class equals
transporting both of its original primary-kernel components.

Source: derived here.
-/
theorem coefficientExtPolynomialPrimary_connecting (n m : ℕ) (hnm : n + 1 = m)
    (p q : Polynomial ℤ) (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialKernel θ X S.X₃ n (End.of φ.τ₃) (p * q)) :
    F.coefficientExtPolynomialPrimaryKernelEquiv θ X S.X₁ m (End.of φ.τ₁) p q h
        (F.coefficientExtPolynomialKernelConnecting θ X hS φ n m hnm (p * q) ξ) =
      (F.coefficientExtPolynomialKernelConnecting θ X hS φ n m hnm p
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X S.X₃ n (End.of φ.τ₃) p q h ξ).1,
        F.coefficientExtPolynomialKernelConnecting θ X hS φ n m hnm q
          (F.coefficientExtPolynomialPrimaryKernelEquiv θ X S.X₃ n (End.of φ.τ₃) p q h ξ).2) := by
  exact LinearMap.CoprimeOperators.kernelEquiv_naturality
    (F.coefficientExtPolynomialLinearRingHom θ X S.X₃ n (End.of φ.τ₃))
    (F.coefficientExtPolynomialLinearRingHom θ X S.X₁ m (End.of φ.τ₁))
    (F.coefficientExtConnecting θ X hS n m hnm).hom
    (fun r ζ => F.coefficientExtConnecting_polynomial_apply θ X hS φ n m hnm r ζ)
    p q h ξ

end Connecting

end CategoryTheory.Functor
