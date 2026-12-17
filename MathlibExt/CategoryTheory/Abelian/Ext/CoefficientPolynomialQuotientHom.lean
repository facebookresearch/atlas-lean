/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotient

/-!
# Universal Hom maps of polynomial-image Ext quotients

The Hom group from a polynomial-image quotient is the additive subgroup of
coefficient-linear maps on the original Ext module that kill the original
polynomial operator. The coefficient ring may be noncommutative, so the Hom
comparison is additive; its individual maps remain coefficient-linear.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA w wN

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (Y : D) (n : ℕ)
variable (b : End Y) (p : Polynomial ℤ) (N : ModuleCat.{wN} Aᵐᵒᵖ)

/-- **The additive subgroup of original maps killing the polynomial operator.**
For arbitrary $F$, $\theta$, $p\in\mathbb Z[T]$ and an $A^{\mathrm{op}}$-module $N$,
retain exactly those coefficient-linear maps $f:\operatorname{Ext}^n(F(X),Y)\to N$
whose composition with the original operator $p(b)$ is zero.

Source: derived here.
-/
def coefficientExtPolynomialVanishingHom :
    AddSubgroup (((F.coefficientExtTargetFunctor θ X n).obj Y) →ₗ[Aᵐᵒᵖ] N) where
  carrier := {f | f.comp (F.coefficientExtPolynomialLinearRingHom θ X Y n b p) = 0}
  zero_mem' := by ext ξ; rfl
  add_mem' := by
    intro f g hf hg
    simpa only [LinearMap.add_comp, hf, hg, add_zero]
  neg_mem' := by
    intro f hf
    simpa only [LinearMap.neg_comp, hf, neg_zero]

/-- **The actual quotient-Hom equivalence.** For arbitrary $F$, $\theta$,
$p\in\mathbb Z[T]$ and a coefficient module $N$, precomposing with the original
quotient projection identifies coefficient-linear maps from the quotient with
original coefficient-linear maps killing $p(b)$. The inverse is the native
quotient lift of the same original map.

Source: derived here.
-/
def coefficientExtPolynomialQuotientHomEquiv :
    (F.coefficientExtPolynomialQuotient θ X Y n b p →ₗ[Aᵐᵒᵖ] N) ≃+
      F.coefficientExtPolynomialVanishingHom θ X Y n b p N where
  toFun f := ⟨f.comp (F.coefficientExtPolynomialQuotientπ θ X Y n b p).hom, by
    apply LinearMap.ext
    intro ξ
    change f (F.coefficientExtPolynomialQuotientπ θ X Y n b p
      (F.coefficientExtPolynomialLinearRingHom θ X Y n b p ξ)) = 0
    have hz := ConcreteCategory.congr_hom
      (F.coefficientExtPolynomial_operator_comp_quotientπ θ X Y n b p) ξ
    rw [hz]
    exact f.map_zero⟩
  invFun f := (F.coefficientExtPolynomialImage θ X Y n b p).liftQ f.val (by
    intro ξ hξ
    rcases hξ with ⟨ζ, rfl⟩
    change f.val (F.coefficientExtPolynomialLinearRingHom θ X Y n b p ζ) = 0
    exact congrArg (fun g => g ζ) f.property)
  left_inv f := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ζ, rfl⟩ := (F.coefficientExtPolynomialImage θ X Y n b p).mkQ_surjective ξ
    rfl
  right_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro ξ
    rfl
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro ξ
    rfl

/-- **The universal forward map retains original representatives.** For arbitrary
$F$, $\theta$, $p\in\mathbb Z[T]$ and a coefficient-linear quotient map $f$, the
forward Hom equivalence evaluates at an original class by first applying the
original quotient projection and then $f$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientHomEquiv_apply
    (f : F.coefficientExtPolynomialQuotient θ X Y n b p →ₗ[Aᵐᵒᵖ] N)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientHomEquiv θ X Y n b p N f ξ =
      f (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) := rfl

/-- **The universal inverse is the same original map on representatives.** For
arbitrary $F$, $\theta$, $p\in\mathbb Z[T]$ and an original map killing $p(b)$,
its quotient lift sends the class of $\xi$ to its original value at $\xi$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientHomEquiv_symm_apply
    (f : F.coefficientExtPolynomialVanishingHom θ X Y n b p N)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialQuotientHomEquiv θ X Y n b p N).symm f
      (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) = f.val ξ := rfl

end CategoryTheory.Functor
