/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotient
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialExactTarget
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialConnecting

/-!
# Exact target and connecting maps on polynomial-image quotients

The genuine Ext map of an exact additive target functor descends through the
original polynomial images. So does a connecting map induced by an actual
endomorphism of a short exact sequence. Both quotient maps retain their literal
original Ext values; the source functor $F$ remains arbitrary.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u'' uA w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)

section ExactTarget

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **The genuine exact-target map of polynomial quotients.** For arbitrary $F$,
$\theta$, exact additive $H$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$,
the original Ext image under $H$ descends from the quotient by $p(b)$ to the
quotient by $p(H(b))$, with the original whiskered coefficient action.

Source: derived here.
-/
def coefficientExtPolynomialQuotientExactTargetMap (X : C) (Y : D) (n : ℕ)
    (b : End Y) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotient θ X Y n b p ⟶
      (F ⋙ H).coefficientExtPolynomialQuotient (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p :=
  ModuleCat.ofHom
    ((F.coefficientExtPolynomialImage θ X Y n b p).mapQ
      ((F ⋙ H).coefficientExtPolynomialImage (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p)
      (F.coefficientExtExactTargetMap θ H X Y n).hom (by
        intro ξ hξ
        rcases hξ with ⟨ζ, rfl⟩
        refine ⟨F.coefficientExtExactTargetMap θ H X Y n ζ, ?_⟩
        exact (ConcreteCategory.congr_hom
          (F.coefficientExtPolynomialRingHom_exactTarget θ H X Y n b p) ζ).symm))

/-- **The exact quotient reader is the original Ext image.** For arbitrary $F$,
$\theta$, exact additive $H$ and $p\in\mathbb Z[T]$, the computed quotient map
sends an original class $\xi$ to the class of its genuine Ext image under $H$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientExactTargetMap_π (X : C) (Y : D)
    (n : ℕ) (b : End Y) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b p
        (F.coefficientExtPolynomialQuotientπ θ X Y n b p ξ) =
      (F ⋙ H).coefficientExtPolynomialQuotientπ (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p
          (F.coefficientExtExactTargetMap θ H X Y n ξ) := rfl

end ExactTarget

section Connecting

variable (X : C) {S : ShortComplex D} (hS : S.ShortExact) (φ : S ⟶ S)

/-- **The connecting map descends through original polynomial images.** For
arbitrary $F$, $\theta$, an actual short exact $S$ with endomorphism $\phi$ and
$n+1=m$, its connecting map carries the quotient by $p(\phi_3)$ to that by
$p(\phi_1)$ in degree $m$.

Source: derived here.
-/
def coefficientExtPolynomialQuotientConnecting (n m : ℕ) (h : n + 1 = m)
    (p : Polynomial ℤ) :
    F.coefficientExtPolynomialQuotient θ X S.X₃ n (End.of φ.τ₃) p ⟶
      F.coefficientExtPolynomialQuotient θ X S.X₁ m (End.of φ.τ₁) p :=
  ModuleCat.ofHom
    ((F.coefficientExtPolynomialImage θ X S.X₃ n (End.of φ.τ₃) p).mapQ
      (F.coefficientExtPolynomialImage θ X S.X₁ m (End.of φ.τ₁) p)
      (F.coefficientExtConnecting θ X hS n m h).hom (by
        intro ξ hξ
        rcases hξ with ⟨ζ, rfl⟩
        exact ⟨F.coefficientExtConnecting θ X hS n m h ζ,
          (F.coefficientExtConnecting_polynomial_apply θ X hS φ n m h p ζ).symm⟩))

/-- **The quotient connecting class is the original Yoneda product.** For
arbitrary $F$, $\theta$, $S$, $\phi$ and $n+1=m$, the computed quotient connecting
map sends $[\xi]$ to the class of its original product with the extension class
of $S$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialQuotientConnecting_π (n m : ℕ)
    (h : n + 1 = m) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj S.X₃) :
    F.coefficientExtPolynomialQuotientConnecting θ X hS φ n m h p
        (F.coefficientExtPolynomialQuotientπ θ X S.X₃ n (End.of φ.τ₃) p ξ) =
      F.coefficientExtPolynomialQuotientπ θ X S.X₁ m (End.of φ.τ₁) p
        (F.coefficientExtConnecting θ X hS n m h ξ) := rfl

end Connecting

end CategoryTheory.Functor
