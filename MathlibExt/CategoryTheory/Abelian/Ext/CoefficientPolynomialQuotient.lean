/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Quotients by polynomial images in coefficient-module Ext

For an arbitrary source functor $F$ into an abelian category, a coefficient ring
map $\theta:A\to\operatorname{End}(F)$ and $b\in\operatorname{End}(Y)$, the image of
$p(b)$ on $\operatorname{Ext}^n(F(X),Y)$ is an $A^{\mathrm{op}}$-submodule. Its
quotient and projection retain the original polynomial operator and Ext classes.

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

/-- **The same polynomial representation as linear endomorphisms.** For arbitrary
$F$, $\theta$, degree $n$ and $b\in\operatorname{End}(Y)$, apply the existing
categorical-to-linear endomorphism equivalence to the original polynomial
representation. Both representations act on the same Ext classes.

Source: derived here.
-/
def coefficientExtPolynomialLinearRingHom (b : End Y) :
    Polynomial ℤ →+* Module.End Aᵐᵒᵖ ((F.coefficientExtTargetFunctor θ X n).obj Y) :=
  (ModuleCat.endRingEquiv (R := Aᵐᵒᵖ)
    ((F.coefficientExtTargetFunctor θ X n).obj Y)).toRingHom.comp
      (F.coefficientExtPolynomialRingHom θ X Y n b)

/-- **The original linear polynomial value.** For arbitrary $F$, $\theta$,
$b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, the linear representation
has exactly the original target-polynomial action on every degree-$n$ class.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialLinearRingHom_apply (b : End Y)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialLinearRingHom θ X Y n b p ξ =
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ := rfl

/-- **Integer polynomials retain their original constant action.** For arbitrary
$F$, $\theta$, degree $n$, $b\in\operatorname{End}(Y)$ and $z\in\mathbb Z$, the
constant polynomial acts as the integer $z$ in the original linear endomorphism
ring of the coefficient module.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialLinearRingHom_C (b : End Y) (z : ℤ) :
    F.coefficientExtPolynomialLinearRingHom θ X Y n b (Polynomial.C z) = z := by
  change (ModuleCat.endRingEquiv (R := Aᵐᵒᵖ)
    ((F.coefficientExtTargetFunctor θ X n).obj Y))
      (F.coefficientExtPolynomialRingHom θ X Y n b (Polynomial.C z)) = z
  rw [coefficientExtPolynomialRingHom_C, map_intCast]

/-- **The original polynomial-image submodule.** For arbitrary $F$, $\theta$,
$b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, take the actual range of the
original degree-$n$ coefficient-linear operator $p(b)$.

Source: derived here.
-/
def coefficientExtPolynomialImage (b : End Y) (p : Polynomial ℤ) :
    Submodule Aᵐᵒᵖ ((F.coefficientExtTargetFunctor θ X n).obj Y) :=
  LinearMap.range (F.coefficientExtPolynomialLinearRingHom θ X Y n b p)

/-- **The coefficient-module quotient by the original polynomial image.** For
arbitrary $F$, $\theta$ and $p\in\mathbb Z[T]$, form
$\operatorname{Ext}^n(F(X),Y)/p(b)\operatorname{Ext}^n(F(X),Y)$ with its existing
$A^{\mathrm{op}}$-module structure.

Source: derived here.
-/
def coefficientExtPolynomialQuotient (b : End Y) (p : Polynomial ℤ) :
    ModuleCat.{w} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (((F.coefficientExtTargetFunctor θ X n).obj Y) ⧸
    F.coefficientExtPolynomialImage θ X Y n b p)

/-- **The original quotient projection.** For arbitrary $F$, $\theta$ and
$p\in\mathbb Z[T]$, use the native module projection onto the quotient by the
actual image of $p(b)$ in degree $n$.

Source: derived here.
-/
def coefficientExtPolynomialQuotientπ (b : End Y) (p : Polynomial ℤ) :
    (F.coefficientExtTargetFunctor θ X n).obj Y ⟶
      F.coefficientExtPolynomialQuotient θ X Y n b p :=
  ModuleCat.ofHom (F.coefficientExtPolynomialImage θ X Y n b p).mkQ

/-- **The original projection is surjective.** For arbitrary $F$, $\theta$,
$b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, every polynomial-image quotient
class has an original degree-$n$ Ext representative.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientπ_surjective (b : End Y) (p : Polynomial ℤ) :
    Function.Surjective (F.coefficientExtPolynomialQuotientπ θ X Y n b p) :=
  (F.coefficientExtPolynomialImage θ X Y n b p).mkQ_surjective

/-- **The original projection is an epimorphism of coefficient modules.** For
arbitrary $F$, $\theta$ and $p\in\mathbb Z[T]$, the native projection onto the
polynomial-image quotient is epi in $A^{\mathrm{op}}$-modules.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientπ_epi (b : End Y) (p : Polynomial ℤ) :
    Epi (F.coefficientExtPolynomialQuotientπ θ X Y n b p) :=
  (ModuleCat.epi_iff_surjective _).2
    (F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p)

/-- **The quotient kills the original polynomial operator.** For arbitrary $F$,
$\theta$ and $p\in\mathbb Z[T]$, applying $p(b)$ and then the original quotient
projection is zero in degree $n$.

Source: derived here.
-/
theorem coefficientExtPolynomial_operator_comp_quotientπ (b : End Y)
    (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ≫
      F.coefficientExtPolynomialQuotientπ θ X Y n b p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  change Submodule.Quotient.mk
    (F.coefficientExtPolynomialLinearRingHom θ X Y n b p ξ) = 0
  exact Submodule.Quotient.mk_eq_zero.mpr ⟨ξ, rfl⟩

/-- **Vanishing in the quotient is the literal image equation.** For arbitrary
$F$, $\theta$ and $p\in\mathbb Z[T]$, an original degree-$n$ class vanishes in the
quotient exactly when it is $p(b)$ applied to another original Ext class.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientπ_eq_zero_iff (b : End Y)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ = 0 ↔
      ∃ ζ : (F.coefficientExtTargetFunctor θ X n).obj Y,
        (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ζ = ξ :=
  Submodule.Quotient.mk_eq_zero

end CategoryTheory.Functor
