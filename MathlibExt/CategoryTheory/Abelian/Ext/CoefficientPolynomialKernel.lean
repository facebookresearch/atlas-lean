/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialNaturality

/-!
# Polynomial kernels in coefficient-module Ext

For an arbitrary source functor $F$ into an abelian category and a coefficient
ring map $\theta$, the kernel of an original polynomial target operator is a
submodule of every Ext degree. Source maps and actual target intertwining maps
induce computed linear maps of these kernels. Polynomial multiples and sums
retain their literal annihilation conditions.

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

/-- **The original polynomial-annihilated submodule.** For arbitrary $F$, a ring
map $\theta:A\to\operatorname{End}(F)$, $b\in\operatorname{End}(Y)$ and
$p\in\mathbb Z[T]$, take the actual kernel of $p(b)$ on the degree-$n$ coefficient
module $\operatorname{Ext}^n(F(X),Y)$.

Source: derived here.
-/
def coefficientExtPolynomialKernel (b : End Y) (p : Polynomial ℤ) :
    Submodule Aᵐᵒᵖ ((F.coefficientExtTargetFunctor θ X n).obj Y) :=
  LinearMap.ker (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom.hom

/-- **The kernel retains the original annihilation equation.** For arbitrary $F$,
$\theta$, $b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, an original Ext class
belongs to the polynomial kernel exactly when its actual polynomial operator
vanishes on that class.

Source: derived here.
-/
@[simp] theorem mem_coefficientExtPolynomialKernel (b : End Y) (p : Polynomial ℤ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    ξ ∈ F.coefficientExtPolynomialKernel θ X Y n b p ↔
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ = 0 := Iff.rfl

/-- **A polynomial multiple annihilates every class killed by its right factor.**
For arbitrary $F$, $\theta$ and $p,q\in\mathbb Z[T]$, a class killed by $p(b)$ is
killed by $(qp)(b)$ in the same Ext degree. The displayed order follows the
actual categorical endomorphism multiplication.

Source: derived here.
-/
theorem coefficientExtPolynomialKernel_mul_left (b : End Y) (p q : Polynomial ℤ) :
    F.coefficientExtPolynomialKernel θ X Y n b p ≤
      F.coefficientExtPolynomialKernel θ X Y n b (q * p) := by
  intro ξ hξ
  change (F.coefficientExtPolynomialRingHom θ X Y n b (q * p)).asHom ξ = 0
  rw [coefficientExtPolynomialRingHom_mul_apply,
    (F.mem_coefficientExtPolynomialKernel θ X Y n b p ξ).1 hξ]
  exact (F.coefficientExtPolynomialRingHom θ X Y n b q).asHom.hom.map_zero

/-- **Common polynomial annihilators are closed under addition.** For arbitrary
$F$, $\theta$ and $p,q\in\mathbb Z[T]$, every original class killed by both $p(b)$
and $q(b)$ is killed by $(p+q)(b)$. This gives the literal inclusion of their
intersection in the sum-polynomial kernel.

Source: derived here.
-/
theorem coefficientExtPolynomialKernel_add (b : End Y) (p q : Polynomial ℤ) :
    F.coefficientExtPolynomialKernel θ X Y n b p ⊓
        F.coefficientExtPolynomialKernel θ X Y n b q ≤
      F.coefficientExtPolynomialKernel θ X Y n b (p + q) := by
  intro ξ hξ
  rcases hξ with ⟨hp, hq⟩
  change (F.coefficientExtPolynomialRingHom θ X Y n b (p + q)).asHom ξ = 0
  rw [map_add]
  change (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ξ +
      (F.coefficientExtPolynomialRingHom θ X Y n b q).asHom ξ = 0
  rw [(F.mem_coefficientExtPolynomialKernel θ X Y n b p ξ).1 hp,
    (F.mem_coefficientExtPolynomialKernel θ X Y n b q ξ).1 hq, add_zero]

variable {X}

/-- **The computed source map of polynomial kernels.** For arbitrary $F$, $\theta$,
$f:X'\to X$, degree $n$ and $p\in\mathbb Z[T]$, original source precomposition
sends the kernel at $F(X)$ into the kernel at $F(X')$. The underlying class is
the original coefficient-linear source map.

Source: derived here.
-/
def coefficientExtPolynomialKernelSourceMap {X' : C} (f : X' ⟶ X)
    (b : End Y) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialKernel θ X Y n b p →ₗ[Aᵐᵒᵖ]
      F.coefficientExtPolynomialKernel θ X' Y n b p where
  toFun ξ := ⟨F.coefficientExtSourceMap θ n f Y ξ, by
    change (F.coefficientExtPolynomialRingHom θ X' Y n b p).asHom
        (F.coefficientExtSourceMap θ n f Y ξ) = 0
    rw [← coefficientExtPolynomialRingHom_source]
    rw [(F.mem_coefficientExtPolynomialKernel θ X Y n b p ξ).1 ξ.property]
    exact (F.coefficientExtSourceMap θ n f Y).hom.map_zero⟩
  map_add' ξ ζ := by
    apply Subtype.ext
    exact (F.coefficientExtSourceMap θ n f Y).hom.map_add ξ ζ
  map_smul' a ξ := by
    apply Subtype.ext
    exact (F.coefficientExtSourceMap θ n f Y).hom.map_smul a ξ

/-- **The original source-map characteristic.** For arbitrary $F$, $\theta$ and
$f:X'\to X$, forgetting the polynomial-kernel condition on its computed source
map gives the original Ext source map on every class.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelSourceMap_val {X' : C} (f : X' ⟶ X)
    (b : End Y) (p : Polynomial ℤ) (ξ : F.coefficientExtPolynomialKernel θ X Y n b p) :
    (F.coefficientExtPolynomialKernelSourceMap θ Y n f b p ξ).val =
      F.coefficientExtSourceMap θ n f Y ξ := rfl

variable (X) {Y}

/-- **The computed target map of polynomial kernels.** For arbitrary $F$, $\theta$,
endomorphisms $b$ of $Y$ and $c$ of $Z$, and an original morphism $f:Y\to Z$
satisfying $bf=fc$, the original Ext target map restricts to a coefficient-linear
map from the kernel of $p(b)$ to the kernel of $p(c)$.

Source: derived here.
-/
def coefficientExtPolynomialKernelTargetMap {Z : D} (b : End Y) (c : End Z)
    (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom) (p : Polynomial ℤ) :
    F.coefficientExtPolynomialKernel θ X Y n b p →ₗ[Aᵐᵒᵖ]
      F.coefficientExtPolynomialKernel θ X Z n c p where
  toFun ξ := ⟨(F.coefficientExtTargetFunctor θ X n).map f ξ, by
    change (F.coefficientExtPolynomialRingHom θ X Z n c p).asHom
        ((F.coefficientExtTargetFunctor θ X n).map f ξ) = 0
    rw [← coefficientExtPolynomialRingHom_target_apply F θ X n b c f hf p]
    rw [(F.mem_coefficientExtPolynomialKernel θ X Y n b p ξ).1 ξ.property]
    exact ((F.coefficientExtTargetFunctor θ X n).map f).hom.map_zero⟩
  map_add' ξ ζ := by
    apply Subtype.ext
    exact ((F.coefficientExtTargetFunctor θ X n).map f).hom.map_add ξ ζ
  map_smul' a ξ := by
    apply Subtype.ext
    exact ((F.coefficientExtTargetFunctor θ X n).map f).hom.map_smul a ξ

/-- **The original target-map characteristic.** For arbitrary $F$, $\theta$ and
$bf=fc$, forgetting the polynomial-kernel condition on the computed target map
gives the original coefficient-linear Ext map of $f$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelTargetMap_val {Z : D}
    (b : End Y) (c : End Z) (f : Y ⟶ Z) (hf : b.asHom ≫ f = f ≫ c.asHom)
    (p : Polynomial ℤ) (ξ : F.coefficientExtPolynomialKernel θ X Y n b p) :
    (F.coefficientExtPolynomialKernelTargetMap θ X n b c f hf p ξ).val =
      (F.coefficientExtTargetFunctor θ X n).map f ξ := rfl

/-- **Composition of the actual polynomial-kernel target maps.** For arbitrary
$F$, $\theta$ and original intertwining maps $f:Y\to Z$, $g:Z\to W$, the computed
kernel map of $fg$ equals the composition of the computed maps of $f$ and $g$.
Their witnesses are the literal original endomorphism equations.

Source: derived here.
-/
theorem coefficientExtPolynomialKernelTargetMap_comp {Z W : D}
    (b : End Y) (c : End Z) (d : End W) (f : Y ⟶ Z) (g : Z ⟶ W)
    (hf : b.asHom ≫ f = f ≫ c.asHom) (hg : c.asHom ≫ g = g ≫ d.asHom)
    (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialKernelTargetMap θ X n c d g hg p).comp
        (F.coefficientExtPolynomialKernelTargetMap θ X n b c f hf p) =
      F.coefficientExtPolynomialKernelTargetMap θ X n b d (f ≫ g)
        (by rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc]) p := by
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  change ((F.coefficientExtTargetFunctor θ X n).map f ≫
      (F.coefficientExtTargetFunctor θ X n).map g) ξ =
    (F.coefficientExtTargetFunctor θ X n).map (f ≫ g) ξ
  exact congrArg (fun k => k ξ) ((F.coefficientExtTargetFunctor θ X n).map_comp f g).symm

end CategoryTheory.Functor
