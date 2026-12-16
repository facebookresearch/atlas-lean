/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtensionUnit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
**Principal presentation and pushout coordinates for bimodule tensor.**

Let $B$ be a commuting $(R,S)$-bimodule, $T_B(X)=X\otimes_R B$ and $A_a(x)=ax$.
The image of the regular principal cokernel presentation is isomorphic to
$B\xrightarrow{A_a}B\to\operatorname{coker}A_a$.
It is short exact whenever $A_a$ is monic; flatness on unrelated sequences is unnecessary.

For a right-linear map $k:R_R\to M$, tensoring its pushout along $\lambda_a$
gives the pushout of $A_a$ and $u_B^{-1}T_B(k)$.
For scalar extension $f:R\to S$ and $k=h_m$, this is the pushout of
$\lambda_{f(a)}$ and $h_{m\otimes1}$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S]
  (B : Type (max uR v)) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
  [SMulCommClass R Sᵐᵒᵖ B]

/-- **Principal bimodule cokernel presentation.**

For a commuting $(R,S)$-bimodule $B$ and $a\in R$, let
$A_a:B\to B$ be $x\mapsto ax$. The complex $B\xrightarrow{A_a}B\to
\operatorname{coker}A_a$ is the canonical right $S$-module cokernel presentation.

Source: derived here.
-/
def bimodulePrincipalSequence (a : R) : ShortComplex (ModuleCat.{max uR v} Sᵐᵒᵖ) :=
  ShortComplex.mk (bimoduleLeftAction R S B a)
    (cokernel.π (bimoduleLeftAction R S B a)) (cokernel.condition _)

/-- **Short exactness under local coefficient regularity.**

For a commuting $(R,S)$-bimodule $B$ and $a\in R$, if $A_a(x)=ax$ is monic,
$B\xrightarrow{A_a}B\to\operatorname{coker}A_a$ is short exact.
The hypothesis concerns this single coefficient action.

Source: derived here.
-/
theorem bimodulePrincipalSequence_shortExact (a : R) [Mono (bimoduleLeftAction R S B a)] :
    (bimodulePrincipalSequence R S B a).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := by change Mono (bimoduleLeftAction R S B a); infer_instance
  epi_g := by change Epi (cokernel.π (bimoduleLeftAction R S B a)); infer_instance

/-- **Tensor image of the principal presentation.**

For a commuting $(R,S)$-bimodule $B$ and $a\in R$, tensoring
$R_R\xrightarrow{\lambda_a}R_R\to R/aR$ gives a complex isomorphic to
$B\xrightarrow{A_a}B\to\operatorname{coker}A_a$. The first two components
are $u_B(x\otimes y)=xy$ and the third is the tensor cokernel coordinate.

Source: derived here.
-/
def rightTensorPrincipalSequenceIso (a : R) :
    (sequence.{uR, v} R a).map (ModuleCat.BalancedTensorRight.tensorFunctor R S B) ≅
      bimodulePrincipalSequence R S B a :=
  ShortComplex.isoMk (rightTensorRegularUnitIso R S B) (rightTensorRegularUnitIso R S B)
    (rightTensorPrincipalCokernelIso R S B a)
    (rightTensorRegularUnitIso_leftMultiplication R S B a).symm
    (rightTensorPrincipalCokernelIso_π R S B a).symm

/-- **Short exactness of the tensor image of a principal presentation.**

For a commuting $(R,S)$-bimodule $B$ and $a\in R$, monicity of $A_a(x)=ax$
makes the image under $T_B$ of $R_R\to R_R\to R/aR$ short exact.
No assertion of exactness of $T_B$ on every complex is made.

Source: derived here.
-/
theorem rightTensorPrincipalSequence_shortExact (a : R)
    [Mono (bimoduleLeftAction R S B a)] :
    ((sequence.{uR, v} R a).map
      (ModuleCat.BalancedTensorRight.tensorFunctor R S B)).ShortExact :=
  ShortComplex.shortExact_of_iso (rightTensorPrincipalSequenceIso R S B a).symm
    (bimodulePrincipalSequence_shortExact R S B a)

/-- **Tensor coordinate of the principal pushout.**

Let $B$ be a commuting $(R,S)$-bimodule, $a\in R$, $M$ a right $R$-module,
and $k:R_R\to M$ right-linear. Tensor extension identifies the pushout of
$\lambda_a$ and $k$ with the right $S$-module pushout of $A_a$ and
$u_B^{-1}T_B(k):B\to T_B(M)$.

Source: derived here.
-/
def rightTensorPrincipalPushoutIso (a : R) {M : ModuleCat.{max uR v} Rᵐᵒᵖ}
    (k : rightRegular.{uR, v} R ⟶ M) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj
        (pushout (leftMultiplication.{uR, v} R a) k) ≅
      pushout (bimoduleLeftAction R S B a)
        ((rightTensorRegularUnitIso R S B).inv ≫
          (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map k) :=
  (PreservesPushout.iso (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
      (leftMultiplication.{uR, v} R a) k).symm ≪≫
    asIso (pushout.map
      ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (leftMultiplication.{uR, v} R a))
      ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map k)
      (bimoduleLeftAction R S B a)
      ((rightTensorRegularUnitIso R S B).inv ≫
        (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map k)
      (rightTensorRegularUnitIso R S B).hom (𝟙 _) (rightTensorRegularUnitIso R S B).hom
      (rightTensorRegularUnitIso_leftMultiplication R S B a)
      (by simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]))

/-- **Regular leg of the tensor pushout coordinate.**

For a commuting $(R,S)$-bimodule $B$, $a\in R$, a right $R$-module $M$ and
$k:R_R\to M$, tensoring the regular-module inclusion in
$\operatorname{pushout}(\lambda_a,k)$ and applying the pushout coordinate equals
$u_B(x\otimes y)=xy$ followed by the $B$-inclusion.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalPushoutIso_inl (a : R) {M : ModuleCat.{max uR v} Rᵐᵒᵖ}
    (k : rightRegular.{uR, v} R ⟶ M) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (pushout.inl (leftMultiplication.{uR, v} R a) k) ≫
      (rightTensorPrincipalPushoutIso R S B a k).hom =
    (rightTensorRegularUnitIso R S B).hom ≫
      pushout.inl (bimoduleLeftAction R S B a)
        ((rightTensorRegularUnitIso R S B).inv ≫
          (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map k) := by
  simp only [rightTensorPrincipalPushoutIso, Iso.trans_hom, Category.assoc,
    PreservesPushout.inl_iso_inv_assoc, asIso_hom, pushout.map, pushout.inl_desc]

/-- **Coefficient leg of the tensor pushout coordinate.**

For a commuting $(R,S)$-bimodule $B$, $a\in R$ and $k:R_R\to M$, tensoring
the $M$-inclusion of its principal pushout gives the $T_B(M)$-inclusion
of the pushout of $A_a$ and $u_B^{-1}T_B(k)$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalPushoutIso_inr (a : R) {M : ModuleCat.{max uR v} Rᵐᵒᵖ}
    (k : rightRegular.{uR, v} R ⟶ M) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (pushout.inr (leftMultiplication.{uR, v} R a) k) ≫
      (rightTensorPrincipalPushoutIso R S B a k).hom =
    pushout.inr (bimoduleLeftAction R S B a)
      ((rightTensorRegularUnitIso R S B).inv ≫
        (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map k) := by
  simp only [rightTensorPrincipalPushoutIso, Iso.trans_hom, Category.assoc,
    PreservesPushout.inr_iso_inv_assoc, asIso_hom, pushout.map, pushout.inr_desc,
    Category.id_comp]

/-- **Scalar-extension pushout of a principal Yoneda representative.**

Let $f:R\to S$, $a\in R$ and $m$ in a right $R$-module $M$.
With $h_m(x)=mx$ and $j_M(m)=m\otimes1$, scalar extension identifies
$E_f(\operatorname{pushout}(\lambda_a,h_m))$ with
$\operatorname{pushout}(\lambda_{f(a)},h_{j_M(m)})$ in right $S$-modules.
This is a pushout identity before any regularity assumption.

Source: derived here.
-/
def principalScalarExtensionPushoutIso (f : R →+* S) (a : R)
    (M : ModuleCat.{max uR uS v} Rᵐᵒᵖ) (m : M) :
    (principalScalarExtension.{uR, uS, v} R S f).obj
        (pushout (leftMultiplication.{uR, max uS v} R a) (regularHomFrom R M m)) ≅
      pushout (leftMultiplication.{uS, max uR v} S (f a))
        (regularHomFrom S ((principalScalarExtension R S f).obj M)
          ((principalScalarExtensionUnit R S f M).hom m)) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  refine rightTensorPrincipalPushoutIso R S (rightRegular.{uS, max uR v} S)
      a (regularHomFrom R M m) ≪≫ pushout.congrHom
      (scalarExtensionAction_eq_leftMultiplication R S f a) ?_
  change (principalScalarExtensionRegularIso R S f).inv ≫
      (principalScalarExtension R S f).map (regularHomFrom R M m) = _
  rw [principalScalarExtension_regularHomFrom, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end ModuleCat.RegularElement
