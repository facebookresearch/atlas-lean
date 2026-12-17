/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorPowers
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientAction

/-!
# Chinese remainder and primary-kernel decompositions of coefficient Ext

Let $F:C\to D$ be an arbitrary functor into an abelian category, let
$\theta:A\to\operatorname{End}(F)$ give the source coefficients, and fix
$b\in\operatorname{End}(Y)$. Integer polynomials in the original target operator
act $A^{\mathrm{op}}$-linearly on every $\operatorname{Ext}^n(F(X),Y)$. Coprime
polynomials give the original Chinese remainder quotient comparison and
primary-kernel decomposition. No exactness or Ext map of $F$ is assumed.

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
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (Y : D) (n : ℕ) (b : End Y)

/-- **The actual product-image intersection in coefficient Ext.** For an
arbitrary functor $F$, coefficient map $\theta:A\to\operatorname{End}(F)$,
$b\in\operatorname{End}(Y)$ and coprime $p,q\in\mathbb Z[T]$, the original
polynomial images in degree $n$ satisfy $p(b)M\cap q(b)M=(pq)(b)M$, where
$M=\operatorname{Ext}^n(F(X),Y)$ with its original $A^{\mathrm{op}}$-module action.

Source: derived here.
-/
theorem coefficientExtPolynomialImage_mul_eq_inf (p q : Polynomial ℤ)
    (h : IsCoprime p q) :
    F.coefficientExtPolynomialImage θ X Y n b (p * q) =
      F.coefficientExtPolynomialImage θ X Y n b p ⊓
        F.coefficientExtPolynomialImage θ X Y n b q :=
  LinearMap.CoprimeOperators.image_mul_eq_inf
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h

/-- **The canonical Chinese remainder Iso on original Ext quotients.** For
arbitrary $F$, $\theta$, $b$ and coprime $p,q\in\mathbb Z[T]$, the two original
quotient readings give an actual $A^{\mathrm{op}}$-module Iso
$M/(pq)(b)M\simeq M/p(b)M\times M/q(b)M$ in every degree $n$.

Source: derived here.
-/
def coefficientExtPolynomialCRTIso (p q : Polynomial ℤ) (h : IsCoprime p q) :
    F.coefficientExtPolynomialQuotient θ X Y n b (p * q) ≅
      ModuleCat.of Aᵐᵒᵖ (F.coefficientExtPolynomialQuotient θ X Y n b p ×
        F.coefficientExtPolynomialQuotient θ X Y n b q) :=
  (LinearMap.CoprimeOperators.quotientEquiv
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h).toModuleIso

/-- **The original two quotient projections characterize the forward Iso.**
For arbitrary $F$, $\theta$, $b$, coprime $p,q$ and an original Ext class $\xi$,
the Chinese remainder Iso reads the literal pair $([\xi]_p,[\xi]_q)$ from
$[\xi]_{pq}$.

Source: derived here.
-/
theorem coefficientExtPolynomialCRTIso_hom_π (p q : Polynomial ℤ)
    (h : IsCoprime p q) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialCRTIso θ X Y n b p q h).hom
        (F.coefficientExtPolynomialQuotientπ θ X Y n b (p * q) ξ) =
      (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ,
        F.coefficientExtPolynomialQuotientπ θ X Y n b q ξ) := rfl

/-- **Every Bezout identity computes the inverse on original quotient classes.**
For arbitrary $F$, $\theta$, $b$, coprime $p,q$ and $up+vq=1$ in $\mathbb Z[T]$,
the inverse Chinese remainder Iso sends $([\xi]_p,[\zeta]_q)$ to
$[v(b)q(b)\xi+u(b)p(b)\zeta]_{pq}$ in the original coefficient Ext quotient.

Source: derived here.
-/
theorem coefficientExtPolynomialCRTIso_inv_π (p q : Polynomial ℤ)
    (h : IsCoprime p q) (u v : Polynomial ℤ) (huv : u * p + v * q = 1)
    (ξ ζ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialCRTIso θ X Y n b p q h).inv
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ,
          F.coefficientExtPolynomialQuotientπ θ X Y n b q ζ) =
      F.coefficientExtPolynomialQuotientπ θ X Y n b (p * q)
        (F.coefficientExtPolynomialLinearRingHom θ X Y n b (v * q) ξ +
          F.coefficientExtPolynomialLinearRingHom θ X Y n b (u * p) ζ) := by
  change (LinearMap.CoprimeOperators.quotientEquiv
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h).symm _ = _
  rw [LinearMap.CoprimeOperators.quotientEquiv_symm_apply _ p q h u v huv,
    LinearMap.CoprimeOperators.join_mk]

/-- **The original primary-kernel intersection is zero.** For arbitrary $F$,
$\theta$, $b$ and coprime $p,q$, the two original polynomial kernels in
$\operatorname{Ext}^n(F(X),Y)$ intersect in the zero $A^{\mathrm{op}}$-submodule.

Source: derived here.
-/
theorem coefficientExtPolynomialKernel_inf_eq_bot (p q : Polynomial ℤ)
    (h : IsCoprime p q) :
    F.coefficientExtPolynomialKernel θ X Y n b p ⊓
      F.coefficientExtPolynomialKernel θ X Y n b q = ⊥ :=
  LinearMap.CoprimeOperators.kernel_inf_eq_bot
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h

/-- **The original product kernel is the sum of both primary kernels.** For
arbitrary $F$, $\theta$, $b$ and coprime $p,q$, the polynomial kernel of $pq$ is
the sum of the original polynomial kernels of $p$ and $q$ in every Ext degree.

Source: derived here.
-/
theorem coefficientExtPolynomialKernel_mul_eq_sup (p q : Polynomial ℤ)
    (h : IsCoprime p q) :
    F.coefficientExtPolynomialKernel θ X Y n b (p * q) =
      F.coefficientExtPolynomialKernel θ X Y n b p ⊔
        F.coefficientExtPolynomialKernel θ X Y n b q :=
  LinearMap.CoprimeOperators.kernel_mul_eq_sup
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h

/-- **The canonical decomposition of actual coefficient Ext kernels.** For
arbitrary $F$, $\theta$, $b$ and coprime integer polynomials $p,q$, the original
product kernel is $A^{\mathrm{op}}$-linearly equivalent to the pair of original
primary kernels. Its inverse is the actual addition of Ext classes.

Source: derived here.
-/
def coefficientExtPolynomialPrimaryKernelEquiv (p q : Polynomial ℤ)
    (h : IsCoprime p q) :
    F.coefficientExtPolynomialKernel θ X Y n b (p * q) ≃ₗ[Aᵐᵒᵖ]
      F.coefficientExtPolynomialKernel θ X Y n b p ×
        F.coefficientExtPolynomialKernel θ X Y n b q :=
  LinearMap.CoprimeOperators.kernelEquiv
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b) p q h

/-- **The inverse primary decomposition retains the original sum.** For
arbitrary $F$, $\theta$, $b$ and coprime $p,q$, the inverse of the canonical
primary-kernel equivalence has value $\xi+\zeta$ on the pair $(\xi,\zeta)$.

Source: derived here.
-/
theorem coefficientExtPolynomialPrimaryKernelEquiv_symm_val (p q : Polynomial ℤ)
    (h : IsCoprime p q)
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b p ×
      F.coefficientExtPolynomialKernel θ X Y n b q) :
    ((F.coefficientExtPolynomialPrimaryKernelEquiv θ X Y n b p q h).symm ξ :
      (F.coefficientExtTargetFunctor θ X n).obj Y) =
      (ξ.1 : (F.coefficientExtTargetFunctor θ X n).obj Y) +
        (ξ.2 : (F.coefficientExtTargetFunctor θ X n).obj Y) := rfl

end CategoryTheory.Functor
