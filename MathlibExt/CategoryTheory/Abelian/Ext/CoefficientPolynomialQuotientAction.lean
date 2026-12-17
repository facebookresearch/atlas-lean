/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotient

/-!
# The original polynomial action on polynomial-image Ext quotients

Integer polynomials in one fixed target endomorphism commute, even though the
full target endomorphism ring need not be commutative. Consequently every
original polynomial operator descends through the image of another. These
computed quotient operators form a ring representation and the defining
polynomial acts by zero.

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

/-- **Polynomials in the same original target operator commute.** For arbitrary
$F$, $\theta$, $b\in\operatorname{End}(Y)$ and $p,q\in\mathbb Z[T]$, the original
coefficient-linear operators satisfy $p(b)q(b)=q(b)p(b)$ in every degree $n$.
The full endomorphism ring is not required to be commutative.

Source: derived here.
-/
theorem coefficientExtPolynomialLinearRingHom_commute (p q : Polynomial ℤ) :
    F.coefficientExtPolynomialLinearRingHom θ X Y n b p *
        F.coefficientExtPolynomialLinearRingHom θ X Y n b q =
      F.coefficientExtPolynomialLinearRingHom θ X Y n b q *
        F.coefficientExtPolynomialLinearRingHom θ X Y n b p := by
  rw [← map_mul, ← map_mul, mul_comm p q]

/-- **The computed quotient polynomial operator.** For arbitrary $F$, $\theta$,
$b\in\operatorname{End}(Y)$ and $p,q\in\mathbb Z[T]$, the original operator $q(b)$
induces a coefficient-linear endomorphism of the quotient by the image of $p(b)$.
Its range condition follows from the original polynomial commutation law.

Source: derived here.
-/
def coefficientExtPolynomialQuotientOperator (p q : Polynomial ℤ) :
    Module.End Aᵐᵒᵖ (F.coefficientExtPolynomialQuotient θ X Y n b p) :=
  (F.coefficientExtPolynomialImage θ X Y n b p).mapQ
    (F.coefficientExtPolynomialImage θ X Y n b p)
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b q) (by
      intro ξ hξ
      rcases hξ with ⟨ζ, rfl⟩
      refine ⟨F.coefficientExtPolynomialLinearRingHom θ X Y n b q ζ, ?_⟩
      exact congrArg (fun f => f ζ)
        (F.coefficientExtPolynomialLinearRingHom_commute θ X Y n b p q))

/-- **The quotient operator reads the original polynomial image.** For arbitrary
$F$, $\theta$, $b$, $p,q\in\mathbb Z[T]$ and an original class $\xi$, the quotient
operator of $q$ sends $[\xi]$ to the original class $[q(b)\xi]$ modulo $p(b)$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientOperator_π (p q : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientOperator θ X Y n b p q
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) =
      F.coefficientExtPolynomialQuotientπ θ X Y n b p
        (F.coefficientExtPolynomialLinearRingHom θ X Y n b q ξ) := rfl

/-- **The original polynomial representation descends to the quotient.** For
arbitrary $F$, $\theta$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, the
computed quotient operators define a ring map from $\mathbb Z[T]$ into the
coefficient-linear endomorphism ring of the quotient by the image of $p(b)$.

Source: derived here.
-/
def coefficientExtPolynomialQuotientRingHom (p : Polynomial ℤ) :
    Polynomial ℤ →+* Module.End Aᵐᵒᵖ (F.coefficientExtPolynomialQuotient θ X Y n b p) where
  toFun := F.coefficientExtPolynomialQuotientOperator θ X Y n b p
  map_one' := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
    rw [coefficientExtPolynomialQuotientOperator_π, map_one]
  map_zero' := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
    simpa only [coefficientExtPolynomialQuotientOperator_π, map_zero,
      LinearMap.zero_apply] using
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p).hom.map_zero
  map_add' q r := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
    change F.coefficientExtPolynomialQuotientOperator θ X Y n b p (q + r)
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ζ) =
      F.coefficientExtPolynomialQuotientOperator θ X Y n b p q
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ζ) +
      F.coefficientExtPolynomialQuotientOperator θ X Y n b p r
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ζ)
    simpa only [coefficientExtPolynomialQuotientOperator_π, map_add,
      LinearMap.add_apply] using
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p).hom.map_add
          (F.coefficientExtPolynomialLinearRingHom θ X Y n b q ζ)
          (F.coefficientExtPolynomialLinearRingHom θ X Y n b r ζ)
  map_mul' q r := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
    change F.coefficientExtPolynomialQuotientOperator θ X Y n b p (q * r)
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ζ) =
      F.coefficientExtPolynomialQuotientOperator θ X Y n b p q
        (F.coefficientExtPolynomialQuotientOperator θ X Y n b p r
          (F.coefficientExtPolynomialQuotientπ θ X Y n b p ζ))
    simp only [coefficientExtPolynomialQuotientOperator_π]
    rw [map_mul]

/-- **The defining polynomial vanishes in the original quotient.** For arbitrary
$F$, $\theta$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, its descended
operator on the quotient by the image of $p(b)$ is zero.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientRingHom_self (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotientRingHom θ X Y n b p p = 0 := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
  exact ConcreteCategory.congr_hom
    (F.coefficientExtPolynomial_operator_comp_quotientπ θ X Y n b p) ζ

end CategoryTheory.Functor
