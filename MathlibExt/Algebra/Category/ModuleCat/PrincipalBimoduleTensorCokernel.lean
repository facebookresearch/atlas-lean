/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalBimoduleTensorUnit
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
**Tensor extension of principal quotient presentations.**

Let $R,S$ be rings and $B$ a commuting left-$R$, right-$S$ bimodule.
Put $T_B(X)=X\otimes_R B$ and let $A_a:B\to B$ be the right-linear map $b\mapsto ab$.
Tensor extension identifies $T_B(R/aR)$ with $\operatorname{coker}(A_a)$.
This uses preservation of cokernels and does not require flatness of $B$.

For $sa=br$, the quotient map induced by $x\mapsto sx$ extends to the cokernel map
with degree-one component $A_r$ and degree-zero component $A_s$.
Composition retains the order $(tr,us)$.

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

/-- **Tensor cokernel coordinate of a principal quotient.**

For a commuting $(R,S)$-bimodule $B$ and $a\in R$, the isomorphism
$T_B(R/aR)\simeq\operatorname{coker}(A_a)$ sends the tensor quotient projection
to $B\to\operatorname{coker}(A_a)$ under $R_R\otimes_R B\simeq B$.

Source: derived here.
-/
def rightTensorPrincipalCokernelIso (a : R) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj (quotient.{uR, v} R a) ≅
      cokernel (bimoduleLeftAction R S B a) :=
  PreservesCokernel.iso (ModuleCat.BalancedTensorRight.tensorFunctor R S B)
      (leftMultiplication.{uR, v} R a) ≪≫
    cokernel.mapIso
      ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (leftMultiplication.{uR, v} R a))
      (bimoduleLeftAction R S B a)
      (rightTensorRegularUnitIso R S B) (rightTensorRegularUnitIso R S B)
      (rightTensorRegularUnitIso_leftMultiplication R S B a)

/-- **Projection formula for tensor extension of a principal quotient.**

For $a\in R$ and a commuting $(R,S)$-bimodule $B$, the tensor projection followed
by $T_B(R/aR)\simeq\operatorname{coker}(A_a)$ equals $u_R$ followed by the cokernel
projection of $A_a$, where $u_R(x\otimes b)=xb$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalCokernelIso_π (a : R) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
        (cokernel.π (leftMultiplication.{uR, v} R a)) ≫
      (rightTensorPrincipalCokernelIso R S B a).hom =
      (rightTensorRegularUnitIso R S B).hom ≫ cokernel.π (bimoduleLeftAction R S B a) := by
  simp only [rightTensorPrincipalCokernelIso, Iso.trans_hom, Category.assoc,
    PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc]

/-- **Presentation square on a bimodule.**

For $a,b,r,s\in R$ with $sa=br$, commuting actions on $B$ give
$A_s\circ A_a=A_b\circ A_r$ as right $S$-linear maps.

Source: derived here.
-/
theorem bimodulePresentation_square (a b r s : R) (h : s * a = b * r) :
    bimoduleLeftAction R S B a ≫ bimoduleLeftAction R S B s =
      bimoduleLeftAction R S B r ≫ bimoduleLeftAction R S B b := by
  simp only [bimoduleLeftAction_comp, h]

/-- **Bimodule quotient morphism of a principal presentation square.**

For $sa=br$, the square $(A_r,A_s)$ gives
$q^B_{r,s}:\operatorname{coker}(A_a)\to\operatorname{coker}(A_b)$.
It acts on coefficient representatives by $x\mapsto sx$.

Source: derived here.
-/
def bimodulePrincipalQuotientMap (a b r s : R) (h : s * a = b * r) :
    cokernel (bimoduleLeftAction R S B a) ⟶ cokernel (bimoduleLeftAction R S B b) :=
  cokernel.map _ _ (bimoduleLeftAction R S B r) (bimoduleLeftAction R S B s)
    (bimodulePresentation_square R S B a b r s h)

/-- **Representative formula for the bimodule quotient map.**

For a commuting $(R,S)$-bimodule $B$ and $sa=br$, $q^B_{r,s}\circ\pi_a=\pi_b\circ A_s$,
where $\pi_a:B\to\operatorname{coker}(A_a)$ and $\pi_b:B\to\operatorname{coker}(A_b)$.

Source: derived here.
-/
@[reassoc]
theorem bimodulePrincipalQuotientMap_π (a b r s : R) (h : s * a = b * r) :
    cokernel.π (bimoduleLeftAction R S B a) ≫ bimodulePrincipalQuotientMap R S B a b r s h =
      bimoduleLeftAction R S B s ≫ cokernel.π (bimoduleLeftAction R S B b) :=
  cokernel.π_desc _ _ _

/-- **Epimorphic tensor projection of the principal quotient.**

For a commuting $(R,S)$-bimodule $B$, tensoring the regular quotient projection
$R_R\to R/aR$ gives an epimorphism. The argument uses its cokernel coordinate.

Source: derived here.
-/
instance rightTensorPrincipalProjection_epi (a : R) :
    Epi ((ModuleCat.BalancedTensorRight.tensorFunctor R S B).map
      (cokernel.π (leftMultiplication.{uR, v} R a))) := by
  let F := ModuleCat.BalancedTensorRight.tensorFunctor R S B
  have hπ : F.map (cokernel.π (leftMultiplication.{uR, v} R a)) =
      cokernel.π (F.map (leftMultiplication.{uR, v} R a)) ≫
        (PreservesCokernel.iso F (leftMultiplication.{uR, v} R a)).inv := by
    apply (cancel_mono (PreservesCokernel.iso F (leftMultiplication.{uR, v} R a)).hom).1
    simp only [Category.assoc, PreservesCokernel.π_iso_hom, Iso.inv_hom_id,
      Category.comp_id]
  rw [hπ]
  infer_instance

/-- **Naturality of tensor extension in a principal presentation square.**

For $sa=br$ and a commuting $(R,S)$-bimodule $B$, the cokernel coordinates
intertwine $T_B(q_{r,s})$ and $q^B_{r,s}$. The source map
$q_{r,s}:R/aR\to R/bR$ is induced by $x\mapsto sx$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorPrincipalCokernelIso_naturality (a b r s : R) (h : s * a = b * r) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map (principalQuotientMap R a b r s h) ≫
        (rightTensorPrincipalCokernelIso R S B b).hom =
      (rightTensorPrincipalCokernelIso R S B a).hom ≫
        bimodulePrincipalQuotientMap R S B a b r s h := by
  let F := ModuleCat.BalancedTensorRight.tensorFunctor R S B
  apply (cancel_epi (F.map (cokernel.π (leftMultiplication.{uR, v} R a)))).1
  calc
    _ = F.map (cokernel.π (leftMultiplication.{uR, v} R a) ≫
          principalQuotientMap R a b r s h) ≫
        (rightTensorPrincipalCokernelIso R S B b).hom := by
      rw [Functor.map_comp, Category.assoc]
    _ = F.map (leftMultiplication.{uR, v} R s) ≫
        F.map (cokernel.π (leftMultiplication.{uR, v} R b)) ≫
        (rightTensorPrincipalCokernelIso R S B b).hom := by
      rw [principalQuotientMap_π, Functor.map_comp, Category.assoc]
    _ = (rightTensorRegularUnitIso R S B).hom ≫
        bimoduleLeftAction R S B s ≫ cokernel.π (bimoduleLeftAction R S B b) := by
      rw [rightTensorPrincipalCokernelIso_π,
        ← Category.assoc, rightTensorRegularUnitIso_leftMultiplication, Category.assoc]
    _ = _ := by
      rw [← Category.assoc, rightTensorPrincipalCokernelIso_π, Category.assoc,
        bimodulePrincipalQuotientMap_π]

/-- **Ordered composition of bimodule principal quotient maps.**

For $sa=br$ and $ub=ct$, the composite right $S$-module quotient morphism has
parameters $(tr,us)$. No ring factors are commuted.

Source: derived here.
-/
theorem bimodulePrincipalQuotientMap_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    bimodulePrincipalQuotientMap R S B a b r s h ≫
        bimodulePrincipalQuotientMap R S B b c t u h' =
      bimodulePrincipalQuotientMap R S B a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  apply (cancel_epi (cokernel.π (bimoduleLeftAction R S B a))).1
  simp only [Category.assoc, bimodulePrincipalQuotientMap_π_assoc,
    bimodulePrincipalQuotientMap_π]
  rw [← Category.assoc, bimoduleLeftAction_comp]

end ModuleCat.RegularElement
