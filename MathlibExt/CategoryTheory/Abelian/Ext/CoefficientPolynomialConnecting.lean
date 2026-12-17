/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientConnecting
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYonedaMiddleBalance

/-!
# Polynomial operators and the original Ext connecting maps

An endomorphism of an original short exact sequence induces endomorphisms on
its first and third objects. In every Ext degree, the genuine connecting map
intertwines their integer polynomial operators. Consequently it sends classes
annihilated by the third-object polynomial into the corresponding first-object
kernel. The source functor $F$ remains arbitrary.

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
variable {S : ShortComplex D} (hS : S.ShortExact) (φ : S ⟶ S)

/-- **The connecting map intertwines the original sequence endomorphism.** For
arbitrary $F$, $\theta$, a short exact sequence $S$ and its actual endomorphism
$\phi$, the coefficient-linear connecting map from degree $n$ to degree $m=n+1$
intertwines the target actions of $\phi_3$ and $\phi_1$. This follows from
naturality of the original extension class of $S$.

Source: derived here.
-/
theorem coefficientExtConnecting_endomorphism (n m : ℕ) (h : n + 1 = m) :
    (F.coefficientExtTargetEndRingHom θ X S.X₃ n (End.of φ.τ₃)).asHom ≫
        F.coefficientExtConnecting θ X hS n m h =
      F.coefficientExtConnecting θ X hS n m h ≫
        (F.coefficientExtTargetEndRingHom θ X S.X₁ m (End.of φ.τ₁)).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  change (ξ.comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hS.extClass h =
    (ξ.comp hS.extClass h).comp (Ext.mk₀ φ.τ₁) (add_zero m)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    ← ShortComplex.ShortExact.extClass_naturality hS hS φ]

/-- **Connecting maps commute with every original integer polynomial.** For
arbitrary $F$, $\theta$, an endomorphism $\phi$ of an actual short exact sequence
$S$, $n+1=m$ and $p\in\mathbb Z[T]$, the original connecting map carries the
action of $p(\phi_3)$ to the action of $p(\phi_1)$.

Source: derived here.
-/
theorem coefficientExtConnecting_polynomial (n m : ℕ) (h : n + 1 = m)
    (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialRingHom θ X S.X₃ n (End.of φ.τ₃) p).asHom ≫
        F.coefficientExtConnecting θ X hS n m h =
      F.coefficientExtConnecting θ X hS n m h ≫
        (F.coefficientExtPolynomialRingHom θ X S.X₁ m (End.of φ.τ₁) p).asHom := by
  rw [coefficientExtPolynomialRingHom_eq_eval₂, coefficientExtPolynomialRingHom_eq_eval₂]
  exact polynomialEnd_intertwining
    (F.coefficientExtTargetEndRingHom θ X S.X₃ n (End.of φ.τ₃))
    (F.coefficientExtTargetEndRingHom θ X S.X₁ m (End.of φ.τ₁))
    (F.coefficientExtConnecting θ X hS n m h)
    (F.coefficientExtConnecting_endomorphism θ X hS φ n m h) p

/-- **The original polynomial connecting equation on classes.** For arbitrary $F$,
$\theta$, $S$, $\phi$, $n+1=m$ and $p\in\mathbb Z[T]$, applying the connecting map
after $p(\phi_3)$ to an original Ext class equals applying $p(\phi_1)$ after its
original connecting class.

Source: derived here.
-/
theorem coefficientExtConnecting_polynomial_apply (n m : ℕ) (h : n + 1 = m)
    (p : Polynomial ℤ) (ξ : (F.coefficientExtTargetFunctor θ X n).obj S.X₃) :
    F.coefficientExtConnecting θ X hS n m h
        ((F.coefficientExtPolynomialRingHom θ X S.X₃ n (End.of φ.τ₃) p).asHom ξ) =
      (F.coefficientExtPolynomialRingHom θ X S.X₁ m (End.of φ.τ₁) p).asHom
        (F.coefficientExtConnecting θ X hS n m h ξ) :=
  congrArg (fun g => g ξ) (F.coefficientExtConnecting_polynomial θ X hS φ n m h p)

/-- **The computed connecting map on polynomial-annihilated classes.** For
arbitrary $F$, $\theta$, an actual short exact $S$ with endomorphism $\phi$,
$n+1=m$ and $p\in\mathbb Z[T]$, the original connecting map restricts to an
$A^{\mathrm{op}}$-linear map from the kernel of $p(\phi_3)$ to that of $p(\phi_1)$.
Its underlying value is the original Yoneda connecting class.

Source: derived here.
-/
def coefficientExtPolynomialKernelConnecting (n m : ℕ) (h : n + 1 = m)
    (p : Polynomial ℤ) :
    F.coefficientExtPolynomialKernel θ X S.X₃ n (End.of φ.τ₃) p →ₗ[Aᵐᵒᵖ]
      F.coefficientExtPolynomialKernel θ X S.X₁ m (End.of φ.τ₁) p where
  toFun ξ := ⟨F.coefficientExtConnecting θ X hS n m h ξ, by
    change (F.coefficientExtPolynomialRingHom θ X S.X₁ m (End.of φ.τ₁) p).asHom
        (F.coefficientExtConnecting θ X hS n m h ξ) = 0
    rw [← coefficientExtConnecting_polynomial_apply F θ X hS φ n m h p]
    rw [(F.mem_coefficientExtPolynomialKernel θ X S.X₃ n (End.of φ.τ₃) p ξ).1 ξ.property]
    exact (F.coefficientExtConnecting θ X hS n m h).hom.map_zero⟩
  map_add' ξ ζ := by
    apply Subtype.ext
    exact (F.coefficientExtConnecting θ X hS n m h).hom.map_add ξ ζ
  map_smul' a ξ := by
    apply Subtype.ext
    exact (F.coefficientExtConnecting θ X hS n m h).hom.map_smul a ξ

/-- **The original extension class is the kernel connecting value.** For arbitrary
$F$, $\theta$, $S$, $\phi$, $n+1=m$ and $p\in\mathbb Z[T]$, forgetting the computed
polynomial-kernel condition returns the original product with the extension
class of $S$.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelConnecting_val (n m : ℕ)
    (h : n + 1 = m) (p : Polynomial ℤ)
    (ξ : F.coefficientExtPolynomialKernel θ X S.X₃ n (End.of φ.τ₃) p) :
    (F.coefficientExtPolynomialKernelConnecting θ X hS φ n m h p ξ).val =
      (show Ext.{w} (F.obj X) S.X₃ n from ξ).comp hS.extClass h := rfl

end CategoryTheory.Functor
