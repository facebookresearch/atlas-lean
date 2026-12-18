/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialRestriction

/-!
# Scalar restriction of polynomial-annihilated Ext classes

For an arbitrary source functor and a coefficient ring map, restricting the
coefficient ring preserves the original polynomial-kernel classes. The linear
equivalence is computed from the existing restriction isomorphism on the full
Ext modules; both round trips retain every original class.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA uB w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A] {B : Type uB} [Ring B]
variable (F : C ⥤ D) (θ : A →+* End F) (r : B →+* A)
variable (X : C) (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ)

/-- **The actual scalar-restriction equivalence of polynomial kernels.** For
arbitrary $F$, $\theta:A\to\operatorname{End}(F)$, $r:B\to A$, $b\in\operatorname{End}(Y)$
and $p\in\mathbb Z[T]$, the original restriction comparison identifies the
$B^{\mathrm{op}}$-module kernel computed with $\theta r$ with the kernel of the
original $A^{\mathrm{op}}$-linear operator after restriction to $B^{\mathrm{op}}$.

Source: derived here.
-/
def coefficientExtPolynomialKernelRestrictionEquiv :
    F.coefficientExtPolynomialKernel (θ.comp r) X Y n b p ≃ₗ[Bᵐᵒᵖ]
      LinearMap.ker ((ModuleCat.restrictScalars r.op).map
        (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom).hom where
  toFun ξ := ⟨(F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y ξ, by
    have hc := congrArg (fun g => g ξ.val)
      (F.coefficientExtPolynomialRingHom_restriction θ r X Y n b p)
    change (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y
        ((F.coefficientExtPolynomialRingHom (θ.comp r) X Y n b p).asHom ξ) =
      ((ModuleCat.restrictScalars r.op).map
        (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom)
          ((F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y ξ) at hc
    rw [show (F.coefficientExtPolynomialRingHom (θ.comp r) X Y n b p).asHom ξ = 0
      from ξ.property,
      show (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y 0 = 0 from
        ((F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y).hom.map_zero] at hc
    exact hc.symm⟩
  invFun ξ := ⟨(F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y ξ, by
    have hc := congrArg (fun g => g ξ.val)
      (F.coefficientExtPolynomialRingHom_restriction_inv θ r X Y n b p)
    change (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y
        (((ModuleCat.restrictScalars r.op).map
          (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom) ξ) =
      (F.coefficientExtPolynomialRingHom (θ.comp r) X Y n b p).asHom
        ((F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y ξ) at hc
    rw [show ((ModuleCat.restrictScalars r.op).map
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom) ξ = 0 from ξ.property,
      show (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y 0 = 0 from
        ((F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y).hom.map_zero] at hc
    exact hc.symm⟩
  left_inv ξ := by
    apply Subtype.ext
    exact congrArg (fun g => g ξ.val)
      (NatTrans.congr_app (F.coefficientExtTargetRestrictionIso θ r X n).hom_inv_id Y)
  right_inv ξ := by
    apply Subtype.ext
    exact congrArg (fun g => g ξ.val)
      (NatTrans.congr_app (F.coefficientExtTargetRestrictionIso θ r X n).inv_hom_id Y)
  map_add' ξ ζ := by
    apply Subtype.ext
    exact ((F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y).hom.map_add ξ ζ
  map_smul' a ξ := by
    apply Subtype.ext
    exact ((F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y).hom.map_smul a ξ

/-- **Restriction retains the original kernel class.** For arbitrary $F$, $\theta$,
$r:B\to A$, degree $n$ and a class killed by $p(b)$, the computed equivalence
has the same original Ext value as the existing restriction comparison.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelRestrictionEquiv_val
    (ξ : F.coefficientExtPolynomialKernel (θ.comp r) X Y n b p) :
    (F.coefficientExtPolynomialKernelRestrictionEquiv θ r X Y n b p ξ).val =
      (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y ξ := rfl

/-- **The inverse retains the original restricted kernel class.** For arbitrary
$F$, $\theta$, $r:B\to A$ and a restricted class killed by $p(b)$, the inverse
kernel equivalence is the original inverse coefficient comparison on Ext.

Source: derived here.
-/
@[simp] theorem coefficientExtPolynomialKernelRestrictionEquiv_symm_val
    (ξ : LinearMap.ker ((ModuleCat.restrictScalars r.op).map
      (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom).hom) :
    ((F.coefficientExtPolynomialKernelRestrictionEquiv θ r X Y n b p).symm ξ).val =
      (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y ξ := rfl

end CategoryTheory.Functor
