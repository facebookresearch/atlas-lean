/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientBiprod

/-!
# Binary decomposition of polynomial coefficient-module Ext actions

For an arbitrary functor $F$ into an abelian category and a coefficient ring
map, the original binary Ext chart carries an integer polynomial in a diagonal
target endomorphism to the two original polynomial actions. It also identifies
the actual annihilation equation with the two component equations.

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
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (Y Z : D) (n : ℕ)

/-- **The original binary chart reads both polynomial components.** For arbitrary
$F$, $\theta$, $b\in\operatorname{End}(Y)$, $c\in\operatorname{End}(Z)$ and
$p\in\mathbb Z[T]$, the coefficient-linear chart for $Y\oplus Z$ sends the action
of $p(\operatorname{diag}(b,c))$ to the original pair of actions $p(b),p(c)$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_biprod (b : End Y) (c : End Z)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj (Y ⊞ Z)) :
    F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n
        ((F.coefficientExtPolynomialRingHom θ X (Y ⊞ Z) n
          (End.of (biprod.map b.asHom c.asHom)) p).asHom ξ) =
      ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom
        (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n ξ).1,
      (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom
        (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n ξ).2) := by
  simp only [coefficientExtTargetBiprodLinearEquiv_apply]
  apply Prod.ext
  · change (F.coefficientExtTargetFunctor θ X n).map biprod.fst
        ((F.coefficientExtPolynomialRingHom θ X (Y ⊞ Z) n
          (End.of (biprod.map b.asHom c.asHom)) p).asHom ξ) =
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom
        ((F.coefficientExtTargetFunctor θ X n).map biprod.fst ξ)
    exact F.coefficientExtPolynomialRingHom_target_apply θ X n
      (End.of (biprod.map b.asHom c.asHom)) b biprod.fst
        (biprod.map_fst b.asHom c.asHom) p ξ
  · change (F.coefficientExtTargetFunctor θ X n).map biprod.snd
        ((F.coefficientExtPolynomialRingHom θ X (Y ⊞ Z) n
          (End.of (biprod.map b.asHom c.asHom)) p).asHom ξ) =
      (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom
        ((F.coefficientExtTargetFunctor θ X n).map biprod.snd ξ)
    exact F.coefficientExtPolynomialRingHom_target_apply θ X n
      (End.of (biprod.map b.asHom c.asHom)) c biprod.snd
        (biprod.map_snd b.asHom c.asHom) p ξ

/-- **The inverse binary chart reconstructs the polynomial action.** For
arbitrary $F$, $\theta$, endomorphisms $b,c$ and $p\in\mathbb Z[T]$, reconstruction
of an original pair of Ext classes commutes with $p(\operatorname{diag}(b,c))$.
The same original inverse binary Ext chart is used on both sides.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_biprod_symm (b : End Y) (c : End Z)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y)
    (ζ : (F.coefficientExtTargetFunctor θ X n).obj Z) :
    (F.coefficientExtPolynomialRingHom θ X (Y ⊞ Z) n
        (End.of (biprod.map b.asHom c.asHom)) p).asHom
          ((F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n).symm (ξ, ζ)) =
      (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n).symm
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ,
          (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom ζ) := by
  apply (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n).injective
  simp only [coefficientExtPolynomialRingHom_biprod, LinearEquiv.apply_symm_apply]

/-- **Diagonal polynomial annihilation is componentwise.** For arbitrary $F$,
$\theta$, endomorphisms $b,c$ and $p\in\mathbb Z[T]$, an original class in
$\operatorname{Ext}^n(F(X),Y\oplus Z)$ is killed by $p(\operatorname{diag}(b,c))$
exactly when its two original binary-chart components are killed by $p(b)$
and $p(c)$.

Source: derived here.
-/
theorem mem_coefficientExtPolynomialKernel_biprod (b : End Y) (c : End Z)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj (Y ⊞ Z)) :
    ξ ∈ F.coefficientExtPolynomialKernel θ X (Y ⊞ Z) n
        (End.of (biprod.map b.asHom c.asHom)) p ↔
      (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n ξ).1 ∈
          F.coefficientExtPolynomialKernel θ X Y n b p ∧
        (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n ξ).2 ∈
          F.coefficientExtPolynomialKernel θ X Z n c p := by
  simp only [mem_coefficientExtPolynomialKernel]
  constructor
  · intro hξ
    have he := congrArg (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n) hξ
    rw [coefficientExtPolynomialRingHom_biprod, LinearEquiv.map_zero] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨hξ, hζ⟩
    apply (F.coefficientExtTargetBiprodLinearEquiv θ X Y Z n).injective
    rw [coefficientExtPolynomialRingHom_biprod, LinearEquiv.map_zero]
    exact Prod.ext hξ hζ

end CategoryTheory.Functor
