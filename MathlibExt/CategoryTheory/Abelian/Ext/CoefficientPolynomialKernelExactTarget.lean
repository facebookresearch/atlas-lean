/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialExactTarget

/-!
# Exact target transport of polynomial Ext kernels

The genuine Ext map of an exact additive target functor restricts to the
original polynomial-annihilated submodules. Its value is the original mapped
Ext class; a class killed by $p(b)$ is carried to a class killed by $p(H(b))$.
Only the target functor $H$ is required to be exact.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u'' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (H : D ⥤ E)
variable [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable (X : C) (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ)

/-- **The computed exact-target map of polynomial kernels.** For arbitrary $F$,
$\theta$, exact additive $H$, degree $n$, $b\in\operatorname{End}(Y)$ and
$p\in\mathbb Z[T]$, the genuine Ext map of $H$ sends the original kernel of $p(b)$
into the kernel of $p(H(b))$, with the original whiskered coefficient ring.

Source: derived here.
-/
def coefficientExtPolynomialKernelExactTargetMap :
    F.coefficientExtPolynomialKernel θ X Y n b p →ₗ[Aᵐᵒᵖ]
      (F ⋙ H).coefficientExtPolynomialKernel (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p where
  toFun ξ := ⟨F.coefficientExtExactTargetMap θ H X Y n ξ, by
    have hc := congrArg (fun g => g ξ.val)
      (F.coefficientExtPolynomialRingHom_exactTarget θ H X Y n b p)
    change F.coefficientExtExactTargetMap θ H X Y n
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ) =
      ((F ⋙ H).coefficientExtPolynomialRingHom (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p).asHom
          (F.coefficientExtExactTargetMap θ H X Y n ξ) at hc
    rw [show (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ = 0
      from ξ.property,
      show F.coefficientExtExactTargetMap θ H X Y n 0 = 0 from
        (F.coefficientExtExactTargetMap θ H X Y n).hom.map_zero] at hc
    exact hc.symm⟩
  map_add' ξ ζ := by
    apply Subtype.ext
    exact (F.coefficientExtExactTargetMap θ H X Y n).hom.map_add ξ ζ
  map_smul' a ξ := by
    apply Subtype.ext
    exact (F.coefficientExtExactTargetMap θ H X Y n).hom.map_smul a ξ

/-- **The actual mapped kernel value.** For arbitrary $F$, $\theta$, exact additive
$H$ and a class killed by $p(b)$, the computed kernel transport has underlying
value equal to the original native Ext image of that class under $H$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelExactTargetMap_val
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b p) :
    (F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b p ξ).val =
      (show Ext.{w} (F.obj X) Y n from ξ).mapExactFunctor H := rfl

/-- **Transported annihilation is the original polynomial equation.** For
arbitrary $F$, $\theta$, exact additive $H$ and a class killed by $p(b)$, its actual
Ext image satisfies the literal equation $p(H(b))H(\xi)=0$ in the mapped target.

Source: derived here.
-/
theorem coefficientExtPolynomialKernelExactTargetMap_annihilated
    (ξ : F.coefficientExtPolynomialKernel θ X Y n b p) :
    ((F ⋙ H).coefficientExtPolynomialRingHom (F.coefficientExtExactTargetRing θ H)
      X (H.obj Y) n (H.mapEndRingHom Y b) p).asHom
        (F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b p ξ).val = 0 :=
  (F.coefficientExtPolynomialKernelExactTargetMap θ H X Y n b p ξ).property

end CategoryTheory.Functor
