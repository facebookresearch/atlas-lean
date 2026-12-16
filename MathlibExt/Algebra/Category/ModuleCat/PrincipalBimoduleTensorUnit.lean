/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalHomCoordinates

/-!
**Regular right-module tensor unit with a bimodule.**

Let $R,S$ be rings and let $B$ be a left $R$, right $S$ bimodule whose actions commute.
Write $T_B(X)=X\otimes_R B$ as a right $S$-module and $R_R$ for the regular right module.
The tensor–Hom adjunction and evaluation at $1$ give an $S$-linear isomorphism
$T_B(R_R)\simeq B$, with $x\otimes b\mapsto xb$ and $b\mapsto1\otimes b$.

Left multiplication by $a\in R$ becomes the $S$-linear left action of $a$ on $B$.
No commutativity or flatness assumption is imposed on either ring or on the bimodule.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory MulOpposite TensorProduct.Balanced

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S]
  (B : Type (max uR v)) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
  [SMulCommClass R Sᵐᵒᵖ B]

/-- **Detection of tensor morphisms by unit classes.**

Let $R,S$ be rings, $B$ a commuting $(R,S)$-bimodule, $C$ a right $S$-module,
and $f,g:R_R\otimes_R B\to C$
right-linear maps. Equality on all classes $1\otimes b$ implies $f=g$.

Source: derived here.
-/
theorem rightTensorRegular_hom_ext {C : ModuleCat.{max uR v} Sᵐᵒᵖ}
    (f g : (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj
      (rightRegular.{uR, v} R) ⟶ C)
    (h : ∀ b : B, f.hom (mk ℤ R (rightRegular.{uR, v} R) B (ULift.up 1) b) =
      g.hom (mk ℤ R (rightRegular.{uR, v} R) B (ULift.up 1) b)) : f = g := by
  apply (ModuleCat.BalancedTensorRight.tensorHomEquiv R S B
    (rightRegular.{uR, v} R) C).injective
  apply (regularHomEquiv R (ModuleCat.BalancedTensorRight.homObj R S B C)).injective
  apply LinearMap.ext
  intro b
  change (ModuleCat.BalancedTensorRight.tensorHomEquiv R S B
      (rightRegular.{uR, v} R) C f).hom (ULift.up 1) b =
    (ModuleCat.BalancedTensorRight.tensorHomEquiv R S B
      (rightRegular.{uR, v} R) C g).hom (ULift.up 1) b
  rw [ModuleCat.BalancedTensorRight.tensorHomEquiv_apply,
    ModuleCat.BalancedTensorRight.tensorHomEquiv_apply]
  exact h b

/-- **Bimodule evaluation of the regular tensor factor.**

Let $R,S$ be rings and $B$ a commuting left-$R$, right-$S$ bimodule.
The map $R_R\otimes_R B\to B$ sends $x\otimes b$ to $xb$ and is right $S$-linear.

Source: derived here.
-/
def rightTensorRegularUnitHom :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj (rightRegular.{uR, v} R) ⟶
      ModuleCat.of Sᵐᵒᵖ B :=
  (ModuleCat.BalancedTensorRight.tensorHomEquiv R S B
    (rightRegular.{uR, v} R) (ModuleCat.of Sᵐᵒᵖ B)).symm
      (regularHomFrom R
        (ModuleCat.BalancedTensorRight.homObj R S B (ModuleCat.of Sᵐᵒᵖ B))
        (LinearMap.id : B →ₗ[Sᵐᵒᵖ] B))

/-- **Evaluation formula on a balanced tensor class.**

For a commuting $(R,S)$-bimodule $B$, the regular tensor evaluation has
$u_R(x\otimes b)=xb$. The coordinate $x$ is read in the original ring $R$.

Source: derived here.
-/
theorem rightTensorRegularUnitHom_mk (x : rightRegular.{uR, v} R) (b : B) :
    (rightTensorRegularUnitHom R S B).hom (mk ℤ R (rightRegular.{uR, v} R) B x b) =
      x.down.unop • b := by
  rw [rightTensorRegularUnitHom, ModuleCat.BalancedTensorRight.tensorHomEquiv_symm_mk,
    regularHomFrom_apply, ModuleCat.BalancedTensorRight.homObj_smul_apply, LinearMap.id_apply]

/-- **Insertion of the regular right-module unit.**

For a commuting $(R,S)$-bimodule $B$, the map $B\to R_R\otimes_R B$ sends
$b$ to $1\otimes b$. It is right $S$-linear.

Source: derived here.
-/
def rightTensorRegularUnitInv :
    ModuleCat.of Sᵐᵒᵖ B ⟶
      (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj (rightRegular.{uR, v} R) :=
  ModuleCat.ofHom
    { toFun b := mk ℤ R (rightRegular.{uR, v} R) B (ULift.up 1) b
      map_add' b c := (mk ℤ R (rightRegular.{uR, v} R) B (ULift.up 1)).map_add b c
      map_smul' t b := by
        exact (TensorProduct.Balanced.rightModule_smul_mk
          ℤ R S (rightRegular.{uR, v} R) B t (ULift.up 1) b).symm }

/-- **Unit-insertion formula.**

For a commuting $(R,S)$-bimodule $B$, $i_R(b)=1\otimes b$ in $R_R\otimes_R B$.

Source: derived here.
-/
theorem rightTensorRegularUnitInv_apply (b : B) :
    (rightTensorRegularUnitInv R S B).hom b =
      mk ℤ R (rightRegular.{uR, v} R) B (ULift.up 1) b := rfl

/-- **Bimodule tensor unit isomorphism.**

For rings $R,S$ and a commuting $(R,S)$-bimodule $B$, evaluation and insertion
are mutually inverse right $S$-linear maps $R_R\otimes_R B\simeq B$.

Source: derived here.
-/
def rightTensorRegularUnitIso :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).obj (rightRegular.{uR, v} R) ≅
      ModuleCat.of Sᵐᵒᵖ B where
  hom := rightTensorRegularUnitHom R S B
  inv := rightTensorRegularUnitInv R S B
  hom_inv_id := by
    apply rightTensorRegular_hom_ext R S B
    intro b
    simp only [ModuleCat.comp_apply, rightTensorRegularUnitHom_mk,
      rightTensorRegularUnitInv_apply, one_smul, ModuleCat.id_apply]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    simp only [ModuleCat.comp_apply, rightTensorRegularUnitInv_apply,
      rightTensorRegularUnitHom_mk, one_smul, ModuleCat.id_apply]

/-- **Left coefficient action as a right-linear map.**

Let $B$ be a commuting left-$R$, right-$S$ bimodule and $a\in R$.
The coefficient action $A_a:B\to B$, $b\mapsto ab$, is right $S$-linear.

Source: derived here.
-/
def bimoduleLeftAction (a : R) : ModuleCat.of Sᵐᵒᵖ B ⟶ ModuleCat.of Sᵐᵒᵖ B :=
  ModuleCat.ofHom
    { toFun b := a • b
      map_add' b c := smul_add a b c
      map_smul' t b := smul_comm a t b }

/-- **Coefficient-action formula.**

For a commuting $(R,S)$-bimodule $B$, the right-linear action satisfies $A_a(b)=ab$.

Source: derived here.
-/
theorem bimoduleLeftAction_apply (a : R) (b : B) :
    (bimoduleLeftAction R S B a).hom b = a • b := rfl

/-- **Ordered composition of coefficient actions.**

For $r,s\in R$ and a commuting $(R,S)$-bimodule $B$, $A_s\circ A_r=A_{sr}$.
The multiplication order agrees with successive left actions on $B$.

Source: derived here.
-/
theorem bimoduleLeftAction_comp (r s : R) :
    bimoduleLeftAction R S B r ≫ bimoduleLeftAction R S B s =
      bimoduleLeftAction R S B (s * r) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change s • (r • b) = (s * r) • b
  exact (mul_smul s r b).symm

/-- **Scalar compatibility of the regular tensor unit.**

Let $R,S$ be rings, $B$ a commuting $(R,S)$-bimodule and $a\in R$.
Under $u_R:R_R\otimes_R B\simeq B$, tensoring $x\mapsto ax$ becomes $b\mapsto ab$:
$u_R\circ T_B(\lambda_a)=A_a\circ u_R$.

Source: derived here.
-/
@[reassoc]
theorem rightTensorRegularUnitIso_leftMultiplication (a : R) :
    (ModuleCat.BalancedTensorRight.tensorFunctor R S B).map (leftMultiplication.{uR, v} R a) ≫
        (rightTensorRegularUnitIso R S B).hom =
      (rightTensorRegularUnitIso R S B).hom ≫ bimoduleLeftAction R S B a := by
  apply rightTensorRegular_hom_ext R S B
  intro b
  simp only [ModuleCat.comp_apply, rightTensorRegularUnitIso,
    ModuleCat.BalancedTensorRight.tensorFunctor, ModuleCat.BalancedTensorRight.tensorMap_mk,
    rightTensorRegularUnitHom_mk, leftMultiplication_unop_apply, mul_one, one_smul,
    bimoduleLeftAction_apply]

end ModuleCat.RegularElement
