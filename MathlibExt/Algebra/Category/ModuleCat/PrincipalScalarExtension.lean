/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalBimoduleTensorKernel
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Opposite

/-!
**Scalar extension of regular principal right-module presentations.**

Let $f:R\to S$ be a ring homomorphism. Give $S_S$ the left $R$-action
$r\cdot x=f(r)x$. The commuting actions define $E_f(X)=X\otimes_R S$.
The regular tensor unit identifies $E_f(R_R)$ with $S_S$ and carries
$E_f(\lambda_a)$ to $\lambda_{f(a)}$.

Consequently $E_f(R/aR)\simeq S/f(a)S$ for every $a\in R$.
When $a$ is left regular in $R$, the first derived object is
$L_1E_f(R/aR)\simeq\ker\lambda_{f(a)}$ in right $S$-modules.
The scalar $f(a)$ may be a zero divisor; no flatness is imposed on $S$ over $R$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Left action through a ring homomorphism.**

For $f:R\to S$, the lifted regular right $S$-module receives the left
$R$-module structure $r\cdot x=f(r)x$. It is obtained by composing the
left regular $S$-action with $f$, independently of its right $S$-action.

Source: derived here.
-/
def scalarExtensionLeftModule : Module R (rightRegular.{uS, max uR v} S) := by
  letI : Module S (rightRegular.{uS, max uR v} S) :=
    inferInstanceAs (Module S (ULift.{max uR v, uS} Sᵐᵒᵖ))
  exact Module.compHom (rightRegular.{uS, max uR v} S) f

/-- **Commuting scalar-extension actions.**

For a ring homomorphism $f:R\to S$, the regular right $S$-module has left
$R$-action $r\cdot x=f(r)x$. Left $R$-action commutes with right $S$-action
by associativity of multiplication in $S$.

Source: derived here.
-/
def scalarExtensionActionsComm :
    letI := scalarExtensionLeftModule.{uR, uS, v} R S f
    SMulCommClass R Sᵐᵒᵖ (rightRegular.{uS, max uR v} S) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  refine ⟨fun r t x => ?_⟩
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f r * (x.down.unop * t.unop) = (f r * x.down.unop) * t.unop
  exact (mul_assoc _ _ _).symm

/-- **Right-module scalar extension.**

For a ring homomorphism $f:R\to S$, define $E_f(X)=X\otimes_R S$ with the
right $S$-module structure on the second tensor factor. The coefficient
is the regular right $S$-module with left action $r\cdot x=f(r)x$.

Source: derived here.
-/
def principalScalarExtension :
    ModuleCat.{max uR uS v} Rᵐᵒᵖ ⥤ ModuleCat.{max uR uS v} Sᵐᵒᵖ :=
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  ModuleCat.BalancedTensorRight.tensorFunctor R S (rightRegular.{uS, max uR v} S)

/-- **Additivity of right-module scalar extension.**

For $f:R\to S$, the functor $E_f(X)=X\otimes_R S$ is additive on right-linear maps.

Source: derived here.
-/
instance principalScalarExtension_additive : (principalScalarExtension R S f).Additive := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  exact ModuleCat.BalancedTensorRight.tensorFunctor_additive R S _

/-- **Tensor–Hom adjunction for scalar extension.**

For $f:R\to S$, $E_f(X)=X\otimes_R S$ is left adjoint to the right-module
Hom functor $C\mapsto\operatorname{Hom}_S(S,C)$ with right $R$-action by $f$.

Source: derived here.
-/
instance principalScalarExtension_isLeftAdjoint :
    (principalScalarExtension R S f).IsLeftAdjoint := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  exact ModuleCat.BalancedTensorRight.tensorFunctor_isLeftAdjoint R S _

/-- **Regular scalar-extension unit.**

For $f:R\to S$, the right $S$-linear isomorphism $E_f(R_R)\simeq S_S$
sends $x\otimes y$ to $f(x)y$ and has inverse $y\mapsto1\otimes y$.

Source: derived here.
-/
def principalScalarExtensionRegularIso :
    (principalScalarExtension.{uR, uS, v} R S f).obj
      (rightRegular.{uR, max uS v} R) ≅ rightRegular.{uS, max uR v} S :=
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  rightTensorRegularUnitIso R S (rightRegular.{uS, max uR v} S)

/-- **Scalar-extension coefficient action.**

For $f:R\to S$ and $a\in R$, the action of $a$ on the scalar-extension
bimodule $S_S$ is the right $S$-linear map $y\mapsto f(a)y$.

Source: derived here.
-/
theorem scalarExtensionAction_eq_leftMultiplication (a : R) :
    letI := scalarExtensionLeftModule.{uR, uS, v} R S f
    letI := scalarExtensionActionsComm.{uR, uS, v} R S f
    bimoduleLeftAction R S (rightRegular.{uS, max uR v} S) a =
      leftMultiplication.{uS, max uR v} S (f a) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  rfl

/-- **Scalar multiplication under the regular extension unit.**

For $f:R\to S$ and $a\in R$, the unit $u_f:E_f(R_R)\simeq S_S$ satisfies
$u_f E_f(\lambda_a)=\lambda_{f(a)}u_f$, where $\lambda_a(x)=ax$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionRegularIso_leftMultiplication (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (leftMultiplication.{uR, max uS v} R a) ≫
      (principalScalarExtensionRegularIso R S f).hom =
    (principalScalarExtensionRegularIso R S f).hom ≫
      leftMultiplication.{uS, max uR v} S (f a) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  change (ModuleCat.BalancedTensorRight.tensorFunctor R S
    (rightRegular.{uS, max uR v} S)).map _ ≫
      (rightTensorRegularUnitIso R S (rightRegular.{uS, max uR v} S)).hom = _
  rw [rightTensorRegularUnitIso_leftMultiplication,
    scalarExtensionAction_eq_leftMultiplication]

/-- **Scalar extension of the principal quotient.**

For $f:R\to S$ and any $a\in R$, preservation of cokernels gives
$E_f(R/aR)\simeq S/f(a)S$. This conclusion does not require either scalar to
be regular and does not require $S$ to be flat over $R$.

Source: derived here.
-/
def principalScalarExtensionQuotientIso (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).obj
      (quotient.{uR, max uS v} R a) ≅ quotient.{uS, max uR v} S (f a) :=
  PreservesCokernel.iso (principalScalarExtension R S f)
      (leftMultiplication.{uR, max uS v} R a) ≪≫
    cokernel.mapIso _ (leftMultiplication.{uS, max uR v} S (f a))
      (principalScalarExtensionRegularIso R S f) (principalScalarExtensionRegularIso R S f)
      (principalScalarExtensionRegularIso_leftMultiplication R S f a)

/-- **Scalar-extension quotient projection.**

For $f:R\to S$ and $a\in R$, the projection formula for
$E_f(R/aR)\simeq S/f(a)S$ is $\theta_a E_f(\pi_a)=\pi_{f(a)}u_f$.
Here $u_f(x\otimes y)=f(x)y$ and $\pi_a:R_R\to R/aR$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionQuotientIso_π (a : R) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (cokernel.π (leftMultiplication.{uR, max uS v} R a)) ≫
      (principalScalarExtensionQuotientIso R S f a).hom =
    (principalScalarExtensionRegularIso R S f).hom ≫
      cokernel.π (leftMultiplication.{uS, max uR v} S (f a)) := by
  simp only [principalScalarExtensionQuotientIso, Iso.trans_hom, Category.assoc,
    PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc]

/-- **Ring-image presentation condition.**

For a ring homomorphism $f:R\to S$ and $sa=br$ in $R$, the mapped parameters
satisfy $f(s)f(a)=f(b)f(r)$. No factors are reordered.

Source: derived here.
-/
theorem scalarExtensionPresentation_condition (a b r s : R) (h : s * a = b * r) :
    f s * f a = f b * f r := by
  simpa only [map_mul] using congrArg f h

/-- **First derived scalar-extension kernel.**

For $f:R\to S$ and left-regular $a\in R$, the projective presentation yields
$L_1E_f(R/aR)\simeq\ker\lambda_{f(a)}$ in right $S$-modules.
The target scalar $f(a)$ need not be left regular.

Source: derived here.
-/
def principalScalarExtensionTorKernelIso (a : R) (ha : IsLeftRegular a) :
    ((principalScalarExtension.{uR, uS, v} R S f).leftDerived 1).obj
      (quotient.{uR, max uS v} R a) ≅
        kernel (leftMultiplication.{uS, max uR v} S (f a)) :=
  projectivePresentationFirstDerivedKernelIso (principalScalarExtension R S f)
      (sequence.{uR, max uS v} R a) (sequence_shortExact.{uR, max uS v} R a ha) ≪≫
    kernel.mapIso _ (leftMultiplication.{uS, max uR v} S (f a))
      (principalScalarExtensionRegularIso R S f) (principalScalarExtensionRegularIso R S f)
      (principalScalarExtensionRegularIso_leftMultiplication R S f a)

/-- **Connecting reader for scalar-extension first derived homology.**

For $f:R\to S$ and left-regular $a\in R$, the inclusion
$L_1E_f(R/aR)\simeq\ker\lambda_{f(a)}\to S_S$ is the principal connecting map
followed by its projective degree-zero augmentation and $u_f(x\otimes y)=f(x)y$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionTorKernelIso_hom_ι (a : R) (ha : IsLeftRegular a) :
    (principalScalarExtensionTorKernelIso.{uR, uS, v} R S f a ha).hom ≫
        kernel.ι (leftMultiplication.{uS, max uR v} S (f a)) =
      projectivePresentationDelta (principalScalarExtension R S f)
          (sequence.{uR, max uS v} R a) (sequence_shortExact.{uR, max uS v} R a ha) ≫
        (principalScalarExtensionRegularIso R S f).hom := by
  simp only [principalScalarExtensionTorKernelIso, Iso.trans_hom, Category.assoc,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc]

/-- **Elementwise kernel of first derived scalar extension.**

For $f:R\to S$ and left-regular $a\in R$,
$L_1E_f(R/aR)$ is right-linearly isomorphic to $\{y\in S_S:f(a)y=0\}$.
The ring and coefficient carrier universes are lifted to a common height.

Source: derived here.
-/
def principalScalarExtensionTorSubmoduleIso (a : R) (ha : IsLeftRegular a) :
    ((principalScalarExtension.{uR, uS, v} R S f).leftDerived 1).obj
      (quotient.{uR, max uS v} R a) ≅
        ModuleCat.of Sᵐᵒᵖ (leftMultiplication.{uS, max uR v} S (f a)).hom.ker :=
  principalScalarExtensionTorKernelIso R S f a ha ≪≫
    ModuleCat.kernelIsoKer (leftMultiplication.{uS, max uR v} S (f a))

end ModuleCat.RegularElement
