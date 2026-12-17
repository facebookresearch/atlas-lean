/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialTarget

/-!
# Naturality of polynomial Ext operators in both original objects

An arbitrary source functor and its coefficient ring action give polynomial
target operators on every Ext degree. Original source maps commute with these
operators. An original target morphism intertwining two endomorphisms also
intertwines every integer polynomial in their Ext actions.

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

/-- **Polynomial source naturality.** For arbitrary $F$, a ring map $\theta$, an
original morphism $f:X'\to X$, an endomorphism $b$ of $Y$ and $p\in\mathbb Z[T]$,
source precomposition commutes with the polynomial target action in every degree.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_source {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtSourceMap θ n f Y
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ) =
      (F.coefficientExtPolynomialRingHom θ X' Y n b p).asHom
        (F.coefficientExtSourceMap θ n f Y ξ) :=
  F.coefficientExtTargetEndRingHom_source θ (Y := Y) (n := n) f _ ξ

/-- **Polynomial target intertwining.** For arbitrary $F$, $\theta$, degree $n$,
endomorphisms $b$ of $Y$ and $c$ of $Z$, and an actual morphism $f:Y\to Z$
satisfying $bf=fc$, the induced coefficient-linear Ext map satisfies
$p(b)f_*=f_*p(c)$ for every $p\in\mathbb Z[T]$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_target (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ≫
        (F.coefficientExtTargetFunctor θ X n).map f =
      (F.coefficientExtTargetFunctor θ X n).map f ≫
        (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom := by
  letI := F.coefficientExtTargetFunctor_additive θ X n
  change (F.coefficientExtTargetFunctor θ X n).map
      (p.eval₂ (Int.castRingHom (End Y)) b).asHom ≫
        (F.coefficientExtTargetFunctor θ X n).map f =
      (F.coefficientExtTargetFunctor θ X n).map f ≫
        (F.coefficientExtTargetFunctor θ X n).map
          (p.eval₂ (Int.castRingHom (End Z)) c).asHom
  rw [← Functor.map_comp, ← Functor.map_comp, polynomialEnd_intertwining b c f hf p]

/-- **The target intertwining equality on an original Ext class.** For arbitrary
$F$, $\theta$, $bf=fc$ and an original degree-$n$ class $\xi$, applying $f_*$ after
$p(b)$ equals applying $p(c)$ after $f_*$. Only the original target morphism $f$
is mapped on Ext.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_target_apply (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtTargetFunctor θ X n).map f
        ((F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ) =
      (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom
        ((F.coefficientExtTargetFunctor θ X n).map f ξ) :=
  congrArg (fun g => g ξ) (F.coefficientExtPolynomialRingHom_target θ X n b c f hf p)

end CategoryTheory.Functor
