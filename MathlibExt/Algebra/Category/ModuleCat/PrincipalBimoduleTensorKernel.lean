/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalBimoduleTensorCokernel
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectivePresentationDeltaKernel
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
**First derived bimodule tensor of a principal quotient.**

Let $R,S$ be rings, $B$ a commuting left-$R$, right-$S$ bimodule, and $a\in R$
left regular. Put $T_B(X)=X\otimes_R B$ and $A_a(b)=ab$.
The projective presentation $R_R\xrightarrow{\lambda_a}R_R\to R/aR$
identifies $L_1T_B(R/aR)$ with $\ker A_a$ as a right $S$-module.
The identification uses the connecting map of this presentation.

For $sa=br$, the first derived map is induced on the kernel by $A_r$,
whereas the quotient map is induced by $A_s$. No flatness of $B$ is required.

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

/-- **Right-linear kernel action of a presentation square.**

Let $B$ be a commuting $(R,S)$-bimodule. For $sa=br$, left action by $r$ gives
$\ker A_a\to\ker A_b$, since $b(rx)=s(ax)$. Here $A_c(x)=cx$.

Source: derived here.
-/
def bimodulePrincipalKernelMap (a b r s : R) (h : s * a = b * r) :
    kernel (bimoduleLeftAction R S B a) ⟶ kernel (bimoduleLeftAction R S B b) :=
  kernel.map _ _ (bimoduleLeftAction R S B r) (bimoduleLeftAction R S B s)
    (bimodulePresentation_square R S B a b r s h)

/-- **Kernel-inclusion formula for the presentation action.**

For a commuting $(R,S)$-bimodule and $sa=br$, the map
$k^B_{r,s}:\ker A_a\to\ker A_b$ satisfies $\iota_b k^B_{r,s}=A_r\iota_a$.

Source: derived here.
-/
@[reassoc]
theorem bimodulePrincipalKernelMap_ι (a b r s : R) (h : s * a = b * r) :
    bimodulePrincipalKernelMap R S B a b r s h ≫ kernel.ι (bimoduleLeftAction R S B b) =
      kernel.ι (bimoduleLeftAction R S B a) ≫ bimoduleLeftAction R S B r :=
  kernel.lift_ι _ _ _

/-- **Ordered composition of kernel actions.**

For a commuting $(R,S)$-bimodule, $sa=br$ and $ub=ct$, successive kernel actions
have parameters $(tr,us)$; their action on a coefficient is $x\mapsto t(rx)$.

Source: derived here.
-/
theorem bimodulePrincipalKernelMap_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    bimodulePrincipalKernelMap R S B a b r s h ≫
        bimodulePrincipalKernelMap R S B b c t u h' =
      bimodulePrincipalKernelMap R S B a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  apply (cancel_mono (kernel.ι (bimoduleLeftAction R S B c))).1
  simp only [Category.assoc, bimodulePrincipalKernelMap_ι,
    bimodulePrincipalKernelMap_ι_assoc, bimoduleLeftAction_comp]

/-- **Connecting-normalized first derived tensor kernel.**

Let $B$ be a commuting $(R,S)$-bimodule and $a\in R$ left regular.
The regular projective presentation gives a right $S$-linear isomorphism
$L_1T_B(R/aR)\simeq\ker A_a$, where $T_B(X)=X\otimes_R B$ and $A_a(x)=ax$.

Source: derived here.
-/
def rightTensorPrincipalTorKernelIso (a : R) (ha : IsLeftRegular a) :
    ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).obj
        (quotient.{uR, v} R a) ≅ kernel (bimoduleLeftAction R S B a) :=
  projectivePresentationFirstDerivedKernelIso
      (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
      (sequence.{uR, v} R a) (sequence_shortExact.{uR, v} R a ha) ≪≫
    kernel.mapIso
      ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (leftMultiplication.{uR, v} R a))
      (bimoduleLeftAction R S B a)
      (rightTensorRegularUnitIso R S B) (rightTensorRegularUnitIso R S B)
      (rightTensorRegularUnitIso_leftMultiplication R S B a)

/-- **Connecting reader of the first derived tensor class.**

For left-regular $a\in R$ and a commuting $(R,S)$-bimodule $B$, inclusion of
$L_1T_B(R/aR)\simeq\ker A_a$ into $B$ is the presentation connecting map
followed by its degree-zero augmentation and $u_R(x\otimes y)=xy$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalTorKernelIso_hom_ι (a : R) (ha : IsLeftRegular a) :
    (rightTensorPrincipalTorKernelIso R S B a ha).hom ≫
        kernel.ι (bimoduleLeftAction R S B a) =
      projectivePresentationDelta (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
          (sequence.{uR, v} R a) (sequence_shortExact.{uR, v} R a ha) ≫
        (rightTensorRegularUnitIso R S B).hom := by
  simp only [rightTensorPrincipalTorKernelIso, Iso.trans_hom, Category.assoc,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc]

/-- **Presentation naturality of first derived bimodule tensor.**

Let $a,b\in R$ be left regular, $sa=br$, and $B$ a commuting $(R,S)$-bimodule.
The quotient map $q_{r,s}([x])=[sx]$ induces $L_1T_B(q_{r,s})$; the kernel
coordinates identify it with $k^B_{r,s}$, induced by $x\mapsto rx$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalTorKernelIso_naturality (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).map
        (principalQuotientMap R a b r s h) ≫
      (rightTensorPrincipalTorKernelIso R S B b hb).hom =
    (rightTensorPrincipalTorKernelIso R S B a ha).hom ≫
      bimodulePrincipalKernelMap R S B a b r s h := by
  apply (cancel_mono (kernel.ι (bimoduleLeftAction R S B b))).1
  have hd := projectivePresentationDelta_naturality
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
    (sequence.{uR, v} R a) (sequence_shortExact.{uR, v} R a ha)
    (sequence.{uR, v} R b) (sequence_shortExact.{uR, v} R b hb)
    (principalPresentationMorphism R a b r s h)
  simpa only [Category.assoc, rightTensorPrincipalTorKernelIso_hom_ι,
    rightTensorPrincipalTorKernelIso_hom_ι_assoc, bimodulePrincipalKernelMap_ι,
    rightTensorRegularUnitIso_leftMultiplication,
    principalPresentationMorphism_τ₁, principalPresentationMorphism_τ₃] using
      congrArg (fun k => k ≫ (rightTensorRegularUnitIso R S B).hom) hd

/-- **Elementwise first derived tensor coordinate.**

For left-regular $a\in R$ and a commuting $(R,S)$-bimodule $B$,
$L_1T_B(R/aR)$ is right-linearly isomorphic to the submodule $\{x\in B:ax=0\}$.
The submodule uses the left $R$-action and the right $S$-module structure.

Source: derived here.
-/
def rightTensorPrincipalTorSubmoduleIso (a : R) (ha : IsLeftRegular a) :
    ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).obj
        (quotient.{uR, v} R a) ≅ ModuleCat.of Sᵐᵒᵖ (bimoduleLeftAction R S B a).hom.ker :=
  rightTensorPrincipalTorKernelIso R S B a ha ≪≫
    ModuleCat.kernelIsoKer (bimoduleLeftAction R S B a)

/-- **Submodule inclusion of the first derived tensor coordinate.**

For left-regular $a\in R$ and a commuting $(R,S)$-bimodule $B$, the inclusion
of the submodule $\{x\in B:ax=0\}$ agrees with the categorical kernel inclusion
under the two first-derived tensor coordinates.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalTorSubmoduleIso_hom_subtype (a : R) (ha : IsLeftRegular a) :
    (rightTensorPrincipalTorSubmoduleIso R S B a ha).hom ≫
        ModuleCat.ofHom (bimoduleLeftAction R S B a).hom.ker.subtype =
      (rightTensorPrincipalTorKernelIso R S B a ha).hom ≫
        kernel.ι (bimoduleLeftAction R S B a) := by
  simp only [rightTensorPrincipalTorSubmoduleIso, Iso.trans_hom, Category.assoc,
    ModuleCat.kernelIsoKer_hom_ker_subtype]

/-- **Derived class of an annihilated coefficient.**

Let $a\in R$ be left regular, $B$ a commuting $(R,S)$-bimodule, and $x\in B$
with $ax=0$. Its class in $L_1T_B(R/aR)$ is defined by the inverse kernel coordinate.

Source: derived here.
-/
def rightTensorPrincipalTorClass (a : R) (ha : IsLeftRegular a) (x : B) (hx : a • x = 0) :
    ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).obj
      (quotient.{uR, v} R a) :=
  (rightTensorPrincipalTorSubmoduleIso R S B a ha).inv.hom ⟨x, hx⟩

/-- **Coefficient reader of the derived class.**

For left-regular $a\in R$, $ax=0$ in a commuting $(R,S)$-bimodule $B$,
and $\xi_x\in L_1T_B(R/aR)$ defined by the inverse kernel coordinate,
the forward submodule reader sends $\xi_x$ to $x$.

Source: derived here.
-/
theorem rightTensorPrincipalTorClass_read (a : R) (ha : IsLeftRegular a)
    (x : B) (hx : a • x = 0) :
    (rightTensorPrincipalTorSubmoduleIso R S B a ha).hom.hom
        (rightTensorPrincipalTorClass R S B a ha x hx) = ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (rightTensorPrincipalTorSubmoduleIso R S B a ha).inv_hom_id _

/-- **Nonvanishing detected by an annihilated coefficient.**

Let $a\in R$ be left regular and $B$ a commuting $(R,S)$-bimodule.
If $ax=0$ and $x\ne0$, its inverse-kernel class is nonzero in $L_1T_B(R/aR)$.

Source: derived here.
-/
theorem rightTensorPrincipalTorClass_ne_zero (a : R) (ha : IsLeftRegular a)
    (x : B) (hx : a • x = 0) (hne : x ≠ 0) :
    rightTensorPrincipalTorClass R S B a ha x hx ≠ 0 := by
  intro h
  have hr := rightTensorPrincipalTorClass_read R S B a ha x hx
  rw [h, map_zero] at hr
  exact hne (congrArg Subtype.val hr.symm)

/-- **Derived presentation action on an annihilated coefficient class.**

For left-regular $a,b\in R$, $sa=br$, and $ax=0$ in a commuting $(R,S)$-bimodule,
the quotient map $q_{r,s}([z])=[sz]$ sends the first-derived class $\xi_x$
to $\xi_{rx}$. The equation $b(rx)=s(ax)=0$ supplies the target kernel condition.

Source: derived here.
-/
theorem rightTensorPrincipalTorClass_map (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (x : B) (hx : a • x = 0) :
    (((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).map
      (principalQuotientMap R a b r s h)).hom (rightTensorPrincipalTorClass R S B a ha x hx) =
    rightTensorPrincipalTorClass R S B b hb (r • x)
      (by rw [← mul_smul, ← h, mul_smul, hx, smul_zero]) := by
  apply (ModuleCat.mono_iff_injective
    (rightTensorPrincipalTorSubmoduleIso R S B b hb).hom).1 inferInstance
  rw [rightTensorPrincipalTorClass_read]
  apply Subtype.ext
  have hn : ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).map
      (principalQuotientMap R a b r s h) ≫
      ((rightTensorPrincipalTorKernelIso R S B b hb).hom ≫
        kernel.ι (bimoduleLeftAction R S B b)) =
      ((rightTensorPrincipalTorKernelIso R S B a ha).hom ≫
        kernel.ι (bimoduleLeftAction R S B a)) ≫ bimoduleLeftAction R S B r := by
    rw [← Category.assoc, rightTensorPrincipalTorKernelIso_naturality,
      Category.assoc, bimodulePrincipalKernelMap_ι, ← Category.assoc]
  rw [← rightTensorPrincipalTorSubmoduleIso_hom_subtype,
    ← rightTensorPrincipalTorSubmoduleIso_hom_subtype] at hn
  have he := ConcreteCategory.congr_hom hn (rightTensorPrincipalTorClass R S B a ha x hx)
  change ((rightTensorPrincipalTorSubmoduleIso R S B b hb).hom.hom
    ((((ModuleCat.BalancedTensorRight.tensorFunctor R S B).leftDerived 1).map
      (principalQuotientMap R a b r s h)).hom
        (rightTensorPrincipalTorClass R S B a ha x hx))).val =
      r • ((rightTensorPrincipalTorSubmoduleIso R S B a ha).hom.hom
        (rightTensorPrincipalTorClass R S B a ha x hx)).val at he
  rw [rightTensorPrincipalTorClass_read] at he
  exact he

end ModuleCat.RegularElement
