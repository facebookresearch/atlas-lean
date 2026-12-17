/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetEnd
public import MathlibExt.CategoryTheory.Preadditive.FunctorEndPolynomialNaturality

/-!
# Polynomial target operators on coefficient modules of Ext

Let $F:\mathcal C\to\mathcal D$ be an arbitrary functor, with $\mathcal D$ abelian,
and $\theta:A\to\operatorname{End}(F)$ a ring map. For every degree $n$, an
endomorphism $b$ of the target $Y$ gives an action of $\mathbb Z[T]$ on
$\operatorname{Ext}^n(F(X),Y)$, linear over $A^{\mathrm{op}}$. The operator of $p$
is original postcomposition by $p(b)$.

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
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (Y : D) (n : ℕ)

/-- **The degreewise polynomial representation.** For arbitrary $F$, a coefficient
ring map $\theta:A\to\operatorname{End}(F)$ and $b\in\operatorname{End}(Y)$, evaluate
$\mathbb Z[T]$ at $b$ and apply the original coefficient-linear target-ring action
on $\operatorname{Ext}^n(F(X),Y)$. Integer coefficients commute with $b$.

Source: derived here.
-/
def coefficientExtPolynomialRingHom (b : End Y) :
    Polynomial ℤ →+* End ((F.coefficientExtTargetFunctor θ X n).obj Y) :=
  (F.coefficientExtTargetEndRingHom θ X Y n).comp
    (Polynomial.eval₂RingHom' (Int.castRingHom (End Y)) b
      (fun z => Int.cast_commute z b))

/-- **The original polynomial action.** For arbitrary $F$, a coefficient map
$\theta$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, the polynomial operator
on $\operatorname{Ext}^n(F(X),Y)$ is postcomposition by the degree-zero class of
$p(b)$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_apply (b : End Y) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ =
      (show Ext.{w} (F.obj X) Y n from ξ).comp
        (Ext.mk₀ (p.eval₂ (Int.castRingHom (End Y)) b).asHom) (add_zero n) :=
  F.coefficientExtTargetEndRingHom_apply θ X Y n _ ξ

/-- **The variable is the original target operator.** For arbitrary $F$, a
coefficient map $\theta$, degree $n$ and $b\in\operatorname{End}(Y)$, the variable
$T$ acts through the original target-ring representation at $b$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialRingHom_X (b : End Y) :
    F.coefficientExtPolynomialRingHom θ X Y n b Polynomial.X =
      F.coefficientExtTargetEndRingHom θ X Y n b := by
  simp [coefficientExtPolynomialRingHom]

/-- **Constant polynomials act by integer endomorphisms.** For arbitrary $F$,
$\theta$, degree $n$ and $z\in\mathbb Z$, the constant polynomial $z$ is the integer
$z$ in the endomorphism ring of the original coefficient module.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialRingHom_C (b : End Y) (z : ℤ) :
    F.coefficientExtPolynomialRingHom θ X Y n b (Polynomial.C z) = z := by
  simp [coefficientExtPolynomialRingHom]

/-- **Powers retain their order.** For arbitrary $F$, $\theta$, degree $n$ and an
endomorphism $b$ of $Y$, the monomial $T^k$ acts by the $k$th power of the actual
target operator on $\operatorname{Ext}^n(F(X),Y)$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialRingHom_X_pow (b : End Y) (k : ℕ) :
    F.coefficientExtPolynomialRingHom θ X Y n b (Polynomial.X ^ k) =
      (F.coefficientExtTargetEndRingHom θ X Y n b) ^ k := by
  rw [map_pow, coefficientExtPolynomialRingHom_X]

/-- **Polynomial multiplication composes the actual operators.** For arbitrary
$F$, $\theta$, degree $n$, $b\in\operatorname{End}(Y)$ and $p,q\in\mathbb Z[T]$,
$(pq)(b)$ acts first by $q(b)$ and then by $p(b)$, matching multiplication in the
categorical endomorphism ring.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_mul_apply (b : End Y)
    (p q : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialRingHom θ X Y n b (p * q)).asHom ξ =
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom
        ((F.coefficientExtPolynomialRingHom θ X Y n b q).asHom ξ) := by
  rw [map_mul]
  rfl

/-- **Polynomial operators commute with source coefficients.** For arbitrary
$F$, $\theta$, degree $n$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, the
operator $p(b)$ is linear over the original restricted coefficient ring
$A^{\mathrm{op}}$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_smul (b : End Y) (p : Polynomial ℤ)
    (a : Aᵐᵒᵖ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom (a • ξ) =
      a • (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ :=
  (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom.hom.map_smul a ξ

/-- **Polynomial evaluation in the actual module endomorphism ring.** For arbitrary
$F$, $\theta$, degree $n$ and $b\in\operatorname{End}(Y)$, the degreewise action of
$p\in\mathbb Z[T]$ is $p$ evaluated at the original coefficient-linear operator
of $b$, with integer coefficients in the module endomorphism ring.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_eq_eval₂ (b : End Y) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialRingHom θ X Y n b p =
      p.eval₂ (Int.castRingHom (End ((F.coefficientExtTargetFunctor θ X n).obj Y)))
        (F.coefficientExtTargetEndRingHom θ X Y n b) := by
  letI := F.coefficientExtTargetFunctor_additive θ X n
  exact (F.coefficientExtTargetFunctor θ X n).mapEndRingHom_eval₂ Y b p

end CategoryTheory.Functor
