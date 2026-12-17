/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYonedaPairing
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialTarget

/-!
# Middle-endomorphism balance in coefficient-linear Yoneda pairings

For an arbitrary functor $F$ into an abelian category, the action of an
endomorphism of the middle object can be moved from the target of the first
Ext factor to the source of the second factor. This is the actual associativity
law of the original Yoneda product, with coefficient linearity retained.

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
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)

/-- **The original middle-endomorphism balance.** For arbitrary $F$, a ring map
$\theta:A\to\operatorname{End}(F)$, $p+q=t$, $b\in\operatorname{End}(Y)$ and
$\beta\in\operatorname{Ext}^q(Y,Z)$, pairing after the target action of $b$ equals
pairing by the original source precomposition of $\beta$ with $b$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_middle {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (b : End Y) (β : Ext.{w} Y Z q) :
    (F.coefficientExtYonedaPairing θ X h β).comp
        (F.coefficientExtTargetEndRingHom θ X Y p b).asHom.hom =
      F.coefficientExtYonedaPairing θ X h
        ((Ext.mk₀ b.asHom).comp β (zero_add q)) := by
  apply LinearMap.ext
  intro ξ
  rw [LinearMap.comp_apply, coefficientExtTargetEndRingHom_apply,
    coefficientExtYonedaPairing_apply, coefficientExtYonedaPairing_apply]
  exact Ext.comp_assoc_of_second_deg_zero ξ (Ext.mk₀ b.asHom) β h

/-- **Balance for actual integer polynomial operators.** For arbitrary $F$, $\theta$,
$p+q=t$, $b\in\operatorname{End}(Y)$ and $s\in\mathbb Z[T]$, acting on the first
factor by $s(b)$ equals precomposing the second Ext factor by the same original
endomorphism $s(b)$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_polynomial_middle {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (b : End Y) (s : Polynomial ℤ) (β : Ext.{w} Y Z q) :
    (F.coefficientExtYonedaPairing θ X h β).comp
        (F.coefficientExtPolynomialRingHom θ X Y p b s).asHom.hom =
      F.coefficientExtYonedaPairing θ X h
        ((Ext.mk₀ (s.eval₂ (Int.castRingHom (End Y)) b).asHom).comp β (zero_add q)) :=
  F.coefficientExtYonedaPairing_middle θ X h _ β

/-- **The final target action remains outside the pairing.** For arbitrary $F$,
$\theta$, $p+q=t$, $c\in\operatorname{End}(Z)$ and
$\beta\in\operatorname{Ext}^q(Y,Z)$, acting by $c$ on the product is the original
pairing with $\beta c$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_target {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (c : End Z) (β : Ext.{w} Y Z q) :
    (F.coefficientExtTargetEndRingHom θ X Z t c).asHom.hom.comp
        (F.coefficientExtYonedaPairing θ X h β) =
      F.coefficientExtYonedaPairing θ X h
        (β.comp (Ext.mk₀ c.asHom) (add_zero q)) := by
  apply LinearMap.ext
  intro ξ
  rw [LinearMap.comp_apply, coefficientExtTargetEndRingHom_apply,
    coefficientExtYonedaPairing_apply, coefficientExtYonedaPairing_apply]
  exact Ext.comp_assoc_of_third_deg_zero ξ β (Ext.mk₀ c.asHom) h

/-- **Polynomial action on the final target.** For arbitrary $F$, $\theta$, $p+q=t$,
$c\in\operatorname{End}(Z)$ and $s\in\mathbb Z[T]$, the product followed by $s(c)$
is the original pairing with the second factor postcomposed by $s(c)$.

Source: derived here.
-/
theorem coefficientExtYonedaPairing_polynomial_target {Y Z : D} {p q t : ℕ}
    (h : p + q = t) (c : End Z) (s : Polynomial ℤ) (β : Ext.{w} Y Z q) :
    (F.coefficientExtPolynomialRingHom θ X Z t c s).asHom.hom.comp
        (F.coefficientExtYonedaPairing θ X h β) =
      F.coefficientExtYonedaPairing θ X h
        (β.comp (Ext.mk₀ (s.eval₂ (Int.castRingHom (End Z)) c).asHom) (add_zero q)) :=
  F.coefficientExtYonedaPairing_target θ X h _ β

end CategoryTheory.Functor
