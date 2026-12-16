/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalBimoduleTensorKernel

/-!
**Coefficient transformations in principal bimodule tensor coordinates.**

Let $B,B'$ be commuting $(R,S)$-bimodules and $\alpha:T_B\to T_{B'}$
a natural transformation of their right-module tensor functors.
Evaluation on the regular module determines a right $S$-linear map $g:B\to B'$.
Naturality with respect to left multiplication proves $g(ax)=ag(x)$.

The principal quotient and first derived coordinates carry $\alpha$ and
$L_1\alpha$ to the cokernel and kernel maps induced by $g$.
This comparison uses the coefficient connecting naturality of the projective presentation.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S]
  (B : Type (max uR v)) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
  [SMulCommClass R Sᵐᵒᵖ B]
  (B' : Type (max uR v)) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
  [SMulCommClass R Sᵐᵒᵖ B']
  (α : ModuleCat.BalancedTensorRight.tensorFunctor R S B ⟶
    ModuleCat.BalancedTensorRight.tensorFunctor R S B')

/-- **Regular coefficient reader of a tensor transformation.**

For commuting $(R,S)$-bimodules $B,B'$ and $\alpha:T_B\to T_{B'}$, define
$g:B\to B'$ by $g=u_{B'}\alpha_{R_R}u_B^{-1}$, where $u_B(x\otimes b)=xb$.
This map is right $S$-linear.

Source: derived here.
-/
def bimoduleTensorCoefficientMap : ModuleCat.of Sᵐᵒᵖ B ⟶ ModuleCat.of Sᵐᵒᵖ B' :=
  (rightTensorRegularUnitIso R S B).inv ≫ α.app (rightRegular.{uR, v} R) ≫
    (rightTensorRegularUnitIso R S B').hom

/-- **Normalization of a tensor transformation on the regular module.**

For $\alpha:T_B\to T_{B'}$ and its coefficient reader $g=u_{B'}\alpha_{R_R}u_B^{-1}$,
the equality $u_{B'}\alpha_{R_R}=g u_B$ holds as right $S$-linear maps.

Source: derived here.
-/
@[reassoc]
theorem bimoduleTensorCoefficientMap_unit :
    α.app (rightRegular.{uR, v} R) ≫ (rightTensorRegularUnitIso R S B').hom =
      (rightTensorRegularUnitIso R S B).hom ≫
        bimoduleTensorCoefficientMap R S B B' α := by
  simp only [bimoduleTensorCoefficientMap, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- **Left-action compatibility earned from tensor naturality.**

For $\alpha:T_B\to T_{B'}$, its right-linear coefficient reader $g:B\to B'$
commutes with every left $R$-action: $g(ax)=ag(x)$. Write $A_a(x)=ax$ on each bimodule.

Source: derived here.
-/
@[reassoc]
theorem bimoduleTensorCoefficientMap_square (a : R) :
    bimoduleLeftAction R S B a ≫ bimoduleTensorCoefficientMap R S B B' α =
      bimoduleTensorCoefficientMap R S B B' α ≫ bimoduleLeftAction R S B' a := by
  apply (cancel_epi (rightTensorRegularUnitIso R S B).hom).1
  calc
    _ = (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
          (leftMultiplication.{uR, v} R a) ≫
        α.app (rightRegular.{uR, v} R) ≫ (rightTensorRegularUnitIso R S B').hom := by
      rw [← Category.assoc, ← rightTensorRegularUnitIso_leftMultiplication,
        Category.assoc, ← bimoduleTensorCoefficientMap_unit]
    _ = α.app (rightRegular.{uR, v} R) ≫
        (ModuleCat.BalancedTensorRight.tensorFunctor R S B').map
          (leftMultiplication.{uR, v} R a) ≫ (rightTensorRegularUnitIso R S B').hom := by
      rw [← Category.assoc, α.naturality, Category.assoc]
    _ = _ := by
      rw [rightTensorRegularUnitIso_leftMultiplication,
        bimoduleTensorCoefficientMap_unit, Category.assoc]

/-- **Coefficient map on the principal kernel.**

For $\alpha:T_B\to T_{B'}$ and its coefficient reader $g$, the equality
$gA_a=A'_a g$ gives $\ker A_a\to\ker A'_a$ as a right $S$-linear map.

Source: derived here.
-/
def bimodulePrincipalKernelCoefficientMap (a : R) :
    kernel (bimoduleLeftAction R S B a) ⟶ kernel (bimoduleLeftAction R S B' a) :=
  kernel.map _ _ (bimoduleTensorCoefficientMap R S B B' α)
    (bimoduleTensorCoefficientMap R S B B' α)
    (bimoduleTensorCoefficientMap_square R S B B' α a)

/-- **Coefficient map on the principal cokernel.**

For $\alpha:T_B\to T_{B'}$ and its coefficient reader $g$, the commuting action
square gives $\operatorname{coker} A_a\to\operatorname{coker} A'_a$.
It sends the class of $x$ to the class of $g(x)$.

Source: derived here.
-/
def bimodulePrincipalCokernelCoefficientMap (a : R) :
    cokernel (bimoduleLeftAction R S B a) ⟶ cokernel (bimoduleLeftAction R S B' a) :=
  cokernel.map _ _ (bimoduleTensorCoefficientMap R S B B' α)
    (bimoduleTensorCoefficientMap R S B B' α)
    (bimoduleTensorCoefficientMap_square R S B B' α a)

/-- **Coefficient naturality of the principal quotient tensor coordinate.**

For $a\in R$ and $\alpha:T_B\to T_{B'}$, the coordinates
$T_B(R/aR)\simeq\operatorname{coker} A_a$ and
$T_{B'}(R/aR)\simeq\operatorname{coker} A'_a$ carry $\alpha_{R/aR}$ to the
cokernel map induced by $g=u_{B'}\alpha_{R_R}u_B^{-1}$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalCokernelIso_coefficient (a : R) :
    α.app (quotient.{uR, v} R a) ≫ (rightTensorPrincipalCokernelIso R S B' a).hom =
      (rightTensorPrincipalCokernelIso R S B a).hom ≫
        bimodulePrincipalCokernelCoefficientMap R S B B' α a := by
  apply (cancel_epi ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
    (cokernel.π (leftMultiplication.{uR, v} R a)))).1
  rw [← Category.assoc, α.naturality, Category.assoc,
    rightTensorPrincipalCokernelIso_π, ← Category.assoc,
    bimoduleTensorCoefficientMap_unit, Category.assoc]
  rw [← Category.assoc, rightTensorPrincipalCokernelIso_π, Category.assoc]
  simp only [bimodulePrincipalCokernelCoefficientMap, cokernel.map, cokernel.π_desc]

/-- **Coefficient naturality of the first derived tensor kernel coordinate.**

For left-regular $a\in R$ and $\alpha:T_B\to T_{B'}$, the kernel coordinates
$L_1T_B(R/aR)\simeq\ker A_a$ and $L_1T_{B'}(R/aR)\simeq\ker A'_a$ carry
$L_1\alpha$ to the kernel map induced by $g=u_{B'}\alpha_{R_R}u_B^{-1}$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalTorKernelIso_coefficient (a : R) (ha : IsLeftRegular a) :
    (α.leftDerived 1).app (quotient.{uR, v} R a) ≫
        (rightTensorPrincipalTorKernelIso R S B' a ha).hom =
      (rightTensorPrincipalTorKernelIso R S B a ha).hom ≫
        bimodulePrincipalKernelCoefficientMap R S B B' α a := by
  apply (cancel_mono (kernel.ι (bimoduleLeftAction R S B' a))).1
  have hd := projectivePresentationDelta_coefficient
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
    (sequence.{uR, v} R a) (sequence_shortExact.{uR, v} R a ha) α
  simpa only [Category.assoc, rightTensorPrincipalTorKernelIso_hom_ι,
    rightTensorPrincipalTorKernelIso_hom_ι_assoc, bimodulePrincipalKernelCoefficientMap,
    kernel.map, kernel.lift_ι, bimoduleTensorCoefficientMap_unit] using
      congrArg (fun k => k ≫ (rightTensorRegularUnitIso R S B').hom) hd

end ModuleCat.RegularElement
