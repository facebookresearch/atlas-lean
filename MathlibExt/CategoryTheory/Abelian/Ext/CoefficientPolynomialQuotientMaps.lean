/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotient

/-!
# Original maps on polynomial-image Ext quotients

An arbitrary source functor and its coefficient ring give computed maps on
quotients by polynomial images. Source maps preserve these images, and target
maps intertwining the original endomorphisms do so as well. All quotient maps
retain their original Ext representatives.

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

/-- **The original source map descends through polynomial images.** For arbitrary
$F$, $\theta$, $f:X'\to X$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$,
original source precomposition induces an $A^{\mathrm{op}}$-linear quotient map
in every Ext degree.

Source: derived here.
-/
def coefficientExtPolynomialQuotientSourceMap {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotient θ X Y n b p ⟶
      F.coefficientExtPolynomialQuotient θ X' Y n b p :=
  ModuleCat.ofHom
    ((F.coefficientExtPolynomialImage θ X Y n b p).mapQ
      (F.coefficientExtPolynomialImage θ X' Y n b p)
      (F.coefficientExtSourceMap θ n f Y).hom (by
        intro ξ hξ
        rcases hξ with ⟨ζ, rfl⟩
        exact ⟨F.coefficientExtSourceMap θ n f Y ζ,
          (F.coefficientExtPolynomialRingHom_source θ (Y := Y) (n := n) f b p ζ).symm⟩))

/-- **The source quotient map retains original classes.** For arbitrary $F$,
$\theta$ and an original $f:X'\to X$, the quotient source map sends the original
class of $\xi$ to the class of its original Ext source precomposition.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientSourceMap_π {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientSourceMap θ f Y n b p
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) =
      F.coefficientExtPolynomialQuotientπ θ X' Y n b p
        (F.coefficientExtSourceMap θ n f Y ξ) := rfl

/-- **Source identities descend to quotient identities.** For arbitrary $F$,
$\theta$, $X,Y,n$ and $p\in\mathbb Z[T]$, the original identity source morphism
induces identity on the polynomial-image quotient.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientSourceMap_id (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotientSourceMap θ (𝟙 X) Y n b p = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
  rw [coefficientExtPolynomialQuotientSourceMap_π]
  have hi : F.coefficientExtSourceMap θ n (𝟙 X) Y = 𝟙 _ :=
    NatTrans.congr_app ((F.coefficientExtFunctor θ n).map_id (Opposite.op X)) Y
  rw [hi]

/-- **The original target intertwiner descends to polynomial quotients.** For
arbitrary $F$, $\theta$, $b\in\operatorname{End}(Y)$, $c\in\operatorname{End}(Z)$ and
an actual $f:Y\to Z$ satisfying $bf=fc$, its original Ext map sends the quotient
by $p(b)$ into the quotient by $p(c)$ in every degree $n$.

Source: derived here.
-/
def coefficientExtPolynomialQuotientTargetMap (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotient θ X Y n b p ⟶
      F.coefficientExtPolynomialQuotient θ X Z n c p :=
  ModuleCat.ofHom
    ((F.coefficientExtPolynomialImage θ X Y n b p).mapQ
      (F.coefficientExtPolynomialImage θ X Z n c p)
      ((F.coefficientExtTargetFunctor θ X n).map f).hom (by
        intro ξ hξ
        rcases hξ with ⟨ζ, rfl⟩
        exact ⟨(F.coefficientExtTargetFunctor θ X n).map f ζ,
          (F.coefficientExtPolynomialRingHom_target_apply θ X n b c f hf p ζ).symm⟩))

/-- **The target quotient map retains original representatives.** For arbitrary
$F$, $\theta$ and an actual target intertwiner $f$, the computed quotient map
sends the class of $\xi$ to the class of its original Ext image under $f$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientTargetMap_π (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) =
      F.coefficientExtPolynomialQuotientπ θ X Z n c p
        ((F.coefficientExtTargetFunctor θ X n).map f ξ) := rfl

end CategoryTheory.Functor
