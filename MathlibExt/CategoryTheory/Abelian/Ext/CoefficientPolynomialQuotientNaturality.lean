/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientSupport

/-!
# Naturality and image support of descended polynomial Ext actions

Original source maps, target intertwiners and genuine exact-target Ext maps
commute with every descended polynomial operator. An annihilating polynomial
therefore annihilates the actual image of each quotient map. This retains the
image condition rather than claiming annihilation of an unrelated target class.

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

/-- **The original quotient source map intertwines every polynomial.** For
arbitrary $F$, $\theta$, $f:X'\to X$, $b\in\operatorname{End}(Y)$ and
$p,q\in\mathbb Z[T]$, source precomposition on the quotient by $p(b)$ commutes
with the original descended operator of $q$.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientSourceMap_operator {X X' : C} (f : X' ⟶ X)
    (Y : D) (n : ℕ) (b : End Y) (p q : Polynomial ℤ)
    (ξ : F.coefficientExtPolynomialQuotient θ X Y n b p) :
    F.coefficientExtPolynomialQuotientSourceMap θ f Y n b p
        (F.coefficientExtPolynomialQuotientOperator θ X Y n b p q ξ) =
      F.coefficientExtPolynomialQuotientOperator θ X' Y n b p q
        (F.coefficientExtPolynomialQuotientSourceMap θ f Y n b p ξ) := by
  obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
  simp only [coefficientExtPolynomialQuotientOperator_π,
    coefficientExtPolynomialQuotientSourceMap_π]
  exact congrArg (F.coefficientExtPolynomialQuotientπ θ X' Y n b p)
    (F.coefficientExtPolynomialRingHom_source θ (Y := Y) (n := n) f b q ζ)

/-- **The original quotient target intertwiner commutes with every polynomial.**
For arbitrary $F$, $\theta$, an actual $f:Y\to Z$ satisfying $bf=fc$ and
$p,q\in\mathbb Z[T]$, the quotient target map carries the descended $q(b)$ action
to the descended $q(c)$ action modulo the respective images of $p$.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientTargetMap_operator (X : C) (n : ℕ) {Y Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p q : Polynomial ℤ) (ξ : F.coefficientExtPolynomialQuotient θ X Y n b p) :
    F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p
        (F.coefficientExtPolynomialQuotientOperator θ X Y n b p q ξ) =
      F.coefficientExtPolynomialQuotientOperator θ X Z n c p q
        (F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p ξ) := by
  obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
  simp only [coefficientExtPolynomialQuotientOperator_π,
    coefficientExtPolynomialQuotientTargetMap_π]
  exact congrArg (F.coefficientExtPolynomialQuotientπ θ X Z n c p)
    (F.coefficientExtPolynomialRingHom_target_apply θ X n b c f hf q ζ)

/-- **Source annihilation controls the actual quotient target image.** For
arbitrary $F$, $\theta$, an original target intertwiner $f$ and a polynomial
$q$ in the source quotient support ideal, $q$ kills every class in the actual
range of the computed quotient target map. The original image condition is
retained in the statement.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientTargetMap_support_image (X : C) (n : ℕ)
    {Y Z : D} (b : End Y) (c : End Z) (f : Y ⟶ Z)
    (hf : b.asHom ≫ f = f ≫ c.asHom) (p q : Polynomial ℤ)
    (hq : q ∈ F.coefficientExtPolynomialQuotientSupportIdeal θ X Y n b p)
    (ξ : F.coefficientExtPolynomialQuotient θ X Z n c p)
    (hξ : ξ ∈ LinearMap.range
      (F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p).hom) :
    F.coefficientExtPolynomialQuotientOperator θ X Z n c p q ξ = 0 := by
  rcases hξ with ⟨ζ, rfl⟩
  rw [← coefficientExtPolynomialQuotientTargetMap_operator]
  rw [(F.mem_coefficientExtPolynomialQuotientSupportIdeal θ X Y n b p q).1 hq ζ]
  exact (F.coefficientExtPolynomialQuotientTargetMap θ X n b c f hf p).hom.map_zero

section ExactTarget

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **The genuine exact-target quotient map intertwines every polynomial.** For
arbitrary $F$, $\theta$, exact additive $H$, $b\in\operatorname{End}(Y)$ and
$p,q\in\mathbb Z[T]$, the original quotient Ext map of $H$ carries the descended
$q(b)$ action to the descended $q(H(b))$ action.

Source: derived here.
-/
theorem coefficientExtPolynomialQuotientExactTargetMap_operator (X : C) (Y : D)
    (n : ℕ) (b : End Y) (p q : Polynomial ℤ)
    (ξ : F.coefficientExtPolynomialQuotient θ X Y n b p) :
    F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b p
        (F.coefficientExtPolynomialQuotientOperator θ X Y n b p q ξ) =
      (F ⋙ H).coefficientExtPolynomialQuotientOperator (F.coefficientExtExactTargetRing θ H)
        X (H.obj Y) n (H.mapEndRingHom Y b) p q
          (F.coefficientExtPolynomialQuotientExactTargetMap θ H X Y n b p ξ) := by
  obtain ⟨ζ, rfl⟩ := F.coefficientExtPolynomialQuotientπ_surjective θ X Y n b p ξ
  simp only [coefficientExtPolynomialQuotientOperator_π,
    coefficientExtPolynomialQuotientExactTargetMap_π]
  exact congrArg
    ((F ⋙ H).coefficientExtPolynomialQuotientπ (F.coefficientExtExactTargetRing θ H)
      X (H.obj Y) n (H.mapEndRingHom Y b) p)
        (ConcreteCategory.congr_hom
          (F.coefficientExtPolynomialRingHom_exactTarget θ H X Y n b q) ζ)

end ExactTarget

end CategoryTheory.Functor
