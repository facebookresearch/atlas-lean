/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionRestrictionAdjunction

/-!
**Full-universe principal models for right scalar extension.**

For $f:R\to S$, put $h=\max(u_R,u_S,v)$. The functor $E_f$ uses the coefficient
regular module with lift parameter $\max(u_R,v)$. The principal restriction and Ext
interfaces use regular modules with lift parameter $h$ on both rings.

The module equivalence between the two target lifts constructs an $S$-linear unit
$E_f(R_R^{h})\simeq S_S^{h}$ while retaining the original coefficient functor $E_f$.
It gives principal quotient and first-derived kernel coordinates on precisely these
full-lift models. Equality of carrier universe bounds is not used as a type identification.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v

/-- **Canonical promotion of the target regular-module lift.**

Let $S$ be a ring and let $R$ be any type used to record the carrier height
$h=\max(u_R,u_S,v)$. The right $S$-linear isomorphism
from the regular module with lift $\max(u_R,v)$ to the regular module with lift $h$
preserves the underlying element of $S$ through the two module lift equivalences.

Source: derived here.
-/
def principalScalarExtensionTargetLiftIso (R : Type uR) (S : Type uS) [Ring S] :
    rightRegular.{uS, max uR v} S ≅ rightRegular.{uS, max uR uS v} S :=
  ((ULift.moduleEquiv : rightRegular.{uS, max uR v} S ≃ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ).trans
    (ULift.moduleEquiv : rightRegular.{uS, max uR uS v} S ≃ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ).symm).toModuleIso

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Underlying element of target lift promotion.**

For $h=\max(u_R,u_S,v)$ and $x\in S_S^{\max(u_R,v)}$, the target lift promotion
maps $x$ to the lift of its original opposite-ring coordinate in $S_S^h$.

Source: derived here.
-/
theorem principalScalarExtensionTargetLiftIso_hom_apply
    (x : rightRegular.{uS, max uR v} S) :
    (principalScalarExtensionTargetLiftIso.{uR, uS, v} R S).hom.hom x = ULift.up x.down := rfl

/-- **Underlying element of inverse target lift promotion.**

For $h=\max(u_R,u_S,v)$ and $x\in S_S^h$, inverse target lift promotion
returns the lift of its original opposite-ring coordinate in $S_S^{\max(u_R,v)}$.

Source: derived here.
-/
theorem principalScalarExtensionTargetLiftIso_inv_apply
    (x : rightRegular.{uS, max uR uS v} S) :
    (principalScalarExtensionTargetLiftIso.{uR, uS, v} R S).inv.hom x = ULift.up x.down := rfl

/-- **Left multiplication through target lift promotion.**

For $s\in S$ and $h=\max(u_R,u_S,v)$, target lift promotion intertwines
$\lambda_s$ on $S_S^{\max(u_R,v)}$ and $\lambda_s$ on $S_S^h$.
Both maps multiply the underlying ring element on the left.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionTargetLiftIso_leftMultiplication (s : S) :
    leftMultiplication.{uS, max uR v} S s ≫
        (principalScalarExtensionTargetLiftIso.{uR, uS, v} R S).hom =
      (principalScalarExtensionTargetLiftIso.{uR, uS, v} R S).hom ≫
        leftMultiplication.{uS, max uR uS v} S s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  rfl

/-- **Full-lift regular unit retaining the coefficient functor.**

For $f:R\to S$ and $h=\max(u_R,u_S,v)$, the unit
$u_f^h:E_f(R_R^h)\simeq S_S^h$ evaluates $x\otimes y$ as $f(x)y$.
The coefficient module of $E_f$ keeps its lift parameter $\max(u_R,v)$.

Source: derived here.
-/
def principalScalarExtensionFullRegularIso :
    (principalScalarExtension.{uR, uS, v} R S f).obj
      (rightRegular.{uR, max uR uS v} R) ≅ rightRegular.{uS, max uR uS v} S :=
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  rightTensorRegularUnitIso.{uR, uS, max uR uS v} R S
      (rightRegular.{uS, max uR v} S) ≪≫ principalScalarExtensionTargetLiftIso R S

/-- **Full-lift multiplication square.**

For $f:R\to S$, $a\in R$ and $h=\max(u_R,u_S,v)$, the full-lift unit satisfies
$u_f^h E_f(\lambda_a)=\lambda_{f(a)}u_f^h$ on the regular modules with lift $h$.
The coefficient functor $E_f$ is unchanged.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionFullRegularIso_leftMultiplication (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (leftMultiplication.{uR, max uR uS v} R a) ≫
      (principalScalarExtensionFullRegularIso R S f).hom =
    (principalScalarExtensionFullRegularIso R S f).hom ≫
      leftMultiplication.{uS, max uR uS v} S (f a) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  have h := rightTensorRegularUnitIso_leftMultiplication.{uR, uS, max uR uS v}
    R S (rightRegular.{uS, max uR v} S) a
  simpa only [principalScalarExtensionFullRegularIso, Iso.trans_hom, Category.assoc,
    scalarExtensionAction_eq_leftMultiplication,
    principalScalarExtensionTargetLiftIso_leftMultiplication] using
      congrArg (fun k => k ≫ (principalScalarExtensionTargetLiftIso R S).hom) h

/-- **Scalar extension on the canonical full-lift quotient models.**

For $f:R\to S$, $a\in R$ and $h=\max(u_R,u_S,v)$, preservation of cokernels
constructs $E_f((R/aR)^h)\simeq(S/f(a)S)^h$ with the unchanged coefficient functor.
No regularity or flatness assumption is needed.

Source: derived here.
-/
def principalScalarExtensionFullQuotientIso (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).obj
      (quotient.{uR, max uR uS v} R a) ≅ quotient.{uS, max uR uS v} S (f a) :=
  PreservesCokernel.iso (principalScalarExtension R S f)
      (leftMultiplication.{uR, max uR uS v} R a) ≪≫
    cokernel.mapIso _ (leftMultiplication.{uS, max uR uS v} S (f a))
      (principalScalarExtensionFullRegularIso R S f) (principalScalarExtensionFullRegularIso R S f)
      (principalScalarExtensionFullRegularIso_leftMultiplication R S f a)

/-- **Full-lift quotient projection formula.**

For $f:R\to S$, $a\in R$ and $h=\max(u_R,u_S,v)$, the quotient coordinate
$\theta_a^h:E_f((R/aR)^h)\simeq(S/f(a)S)^h$ satisfies
$\theta_a^h E_f(\pi_a^h)=\pi_{f(a)}^h u_f^h$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionFullQuotientIso_π (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)) ≫
      (principalScalarExtensionFullQuotientIso R S f a).hom =
    (principalScalarExtensionFullRegularIso R S f).hom ≫
      cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  simp only [principalScalarExtensionFullQuotientIso, Iso.trans_hom, Category.assoc,
    PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc]

/-- **First derived scalar tensor on the canonical full-lift models.**

For $f:R\to S$, left-regular $a\in R$ and $h=\max(u_R,u_S,v)$,
the connecting map gives $L_1E_f((R/aR)^h)\simeq\ker(\lambda_{f(a)}:S_S^h\to S_S^h)$.
The target scalar may be a zero divisor and the coefficient functor is unchanged.

Source: derived here.
-/
def principalScalarExtensionFullTorKernelIso (a : R) (ha : IsLeftRegular a) :
    ((principalScalarExtension.{uR, uS, v} R S f).leftDerived 1).obj
      (quotient.{uR, max uR uS v} R a) ≅
        kernel (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  letI : Projective (sequence.{uR, max uR uS v} R a).X₁ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  letI : Projective (sequence.{uR, max uR uS v} R a).X₂ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  exact projectivePresentationFirstDerivedKernelIso (principalScalarExtension R S f)
      (sequence.{uR, max uR uS v} R a) (sequence_shortExact.{uR, max uR uS v} R a ha) ≪≫
    kernel.mapIso _ (leftMultiplication.{uS, max uR uS v} S (f a))
      (principalScalarExtensionFullRegularIso R S f) (principalScalarExtensionFullRegularIso R S f)
      (principalScalarExtensionFullRegularIso_leftMultiplication R S f a)

/-- **Full regular coefficient unit as the original ring map.**

For $f:R\to S$ and $h=\max(u_R,u_S,v)$, the coefficient unit on $R_R^h$
followed by restriction of $u_f^h:E_f(R_R^h)\simeq S_S^h$ is the regular
right-linear ring map $x\mapsto f(x)$ to the restricted full regular $S$-module.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionFullRegularIso_unit :
    principalScalarExtensionUnit.{uR, uS, v} R S f (rightRegular.{uR, max uR uS v} R) ≫
        (ModuleCat.restrictScalars f.op).map
          (principalScalarExtensionFullRegularIso R S f).hom =
      regularRingHom.{uR, uS, v} f := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (principalScalarExtensionFullRegularIso R S f).hom.hom
    ((principalScalarExtensionUnit R S f (rightRegular.{uR, max uR uS v} R)).hom x) =
      (regularRingHom.{uR, uS, v} f).hom x
  rw [principalScalarExtensionUnit_apply]
  change (principalScalarExtensionTargetLiftIso R S).hom.hom
      ((rightTensorRegularUnitHom.{uR, uS, max uR uS v} R S
        (rightRegular.{uS, max uR v} S)).hom
        (TensorProduct.Balanced.mk ℤ R (rightRegular.{uR, max uR uS v} R)
          (rightRegular.{uS, max uR v} S) x (ULift.up 1))) = _
  rw [rightTensorRegularUnitHom_mk, principalScalarExtensionTargetLiftIso_hom_apply]
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f x.down.unop * 1 = f x.down.unop
  exact mul_one _

/-- **Full quotient unit as the canonical principal ring map.**

For $f:R\to S$, $a\in R$ and the full lift $h$, the coefficient unit on
$(R/aR)^h$ followed by restriction of
$E_f((R/aR)^h)\simeq(S/f(a)S)^h$ equals the principal ring map induced by
$x\mapsto f(x)$. This identifies the scalar tensor coordinate with the original
map used in principal Ext change of rings.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionFullQuotientIso_unit (a : R) :
    principalScalarExtensionUnit.{uR, uS, v} R S f (quotient.{uR, max uR uS v} R a) ≫
        (ModuleCat.restrictScalars f.op).map
          (principalScalarExtensionFullQuotientIso R S f a).hom =
      quotientRightRingMap.{uR, uS, v} f a := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, max uR uS v} R a))).1
  calc
    _ = principalScalarExtensionUnit R S f (rightRegular.{uR, max uR uS v} R) ≫
        (ModuleCat.restrictScalars f.op).map
          ((principalScalarExtension R S f).map
            (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)) ≫
            (principalScalarExtensionFullQuotientIso R S f a).hom) := by
      rw [← Category.assoc, principalScalarExtensionUnit_naturality,
        Category.assoc, Functor.map_comp]
    _ = regularRingHom.{uR, uS, v} f ≫
        (ModuleCat.restrictScalars f.op).map
          (cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a))) := by
      rw [principalScalarExtensionFullQuotientIso_π, Functor.map_comp,
        ← Category.assoc, principalScalarExtensionFullRegularIso_unit]
    _ = _ := (quotientRightRingMap_π f a).symm

end ModuleCat.RegularElement
