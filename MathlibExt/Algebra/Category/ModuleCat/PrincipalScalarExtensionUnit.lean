/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtension
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtRingMap

/-!
**Coefficient unit and principal morphisms under scalar extension.**

For $f:R\to S$, write $E_f(X)=X\otimes_R S$ and let $U_f$ be restriction
of right-module scalars. The coefficient unit $j_M:M\to U_fE_f(M)$ is
$m\mapsto m\otimes1$. Balancing proves $j_M(mr)=j_M(m)f(r)$.

The maps $j_M$ are natural in $M$. A right-linear map $R_R\to M$ with value
$m$ at $1$ extends, under $E_f(R_R)\simeq S_S$, to the right-linear map
$S_S\to E_f(M)$ with value $j_M(m)$ at $1$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite TensorProduct.Balanced

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)
  (M : ModuleCat.{max uR uS v} Rᵐᵒᵖ)

/-- **Coefficient unit of right-module scalar extension.**

Let $f:R\to S$ and $M$ be a right $R$-module. The map
$j_M:M\to U_f(M\otimes_R S)$ sends $m$ to $m\otimes1$.
It is right $R$-linear for the action on the target through $f$.

Source: derived here.
-/
def principalScalarExtensionUnit :
    M ⟶ (ModuleCat.restrictScalars f.op).obj
      ((principalScalarExtension.{uR, uS, v} R S f).obj M) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  refine ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars f.op).obj
    ((principalScalarExtension.{uR, uS, v} R S f).obj M))
    { toFun m := mk ℤ R M (rightRegular.{uS, max uR v} S) m (ULift.up 1)
      map_add' m n := by
        exact LinearMap.congr_fun ((mk ℤ R M (rightRegular.{uS, max uR v} S)).map_add m n) _
      map_smul' t m := ?_ }
  change mk ℤ R M (rightRegular.{uS, max uR v} S) (t • m) (ULift.up 1) =
    f.op t • mk ℤ R M (rightRegular.{uS, max uR v} S) m (ULift.up 1)
  rw [← MulOpposite.op_unop t, balance]
  rw [TensorProduct.Balanced.rightModule_smul_mk
    ℤ R S M (rightRegular.{uS, max uR v} S)]
  apply congrArg (mk ℤ R M (rightRegular.{uS, max uR v} S) m)
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f t.unop * 1 = 1 * f t.unop
  simp only [mul_one, one_mul]

/-- **Tensor representative of the coefficient unit.**

For $f:R\to S$ and a right $R$-module $M$, $j_M(m)=m\otimes1$ in
$U_fE_f(M)$, with $E_f(M)=M\otimes_R S$ and left action $r\cdot x=f(r)x$ on $S$.

Source: derived here.
-/
theorem principalScalarExtensionUnit_apply (m : M) :
    letI := scalarExtensionLeftModule.{uR, uS, v} R S f
    letI := scalarExtensionActionsComm.{uR, uS, v} R S f
    (principalScalarExtensionUnit R S f M).hom m =
      mk ℤ R M (rightRegular.{uS, max uR v} S) m (ULift.up 1) := rfl

/-- **Scalar balancing of the coefficient unit.**

For $f:R\to S$, a right $R$-module $M$, $m\in M$ and $r\in R$,
the coefficient unit satisfies $j_M(mr)=j_M(m)f(r)$ in $E_f(M)$.

Source: derived here.
-/
theorem principalScalarExtensionUnit_smul (r : R) (m : M) :
    (principalScalarExtensionUnit R S f M).hom (op r • m) =
      op (f r) • (principalScalarExtensionUnit R S f M).hom m :=
  (principalScalarExtensionUnit R S f M).hom.map_smul (op r) m

/-- **Coefficient naturality of the scalar-extension unit.**

For $f:R\to S$ and a right $R$-linear map $g:M\to M'$, the units
$j_M:M\to U_fE_f(M)$ satisfy $U_fE_f(g)j_M=j_{M'}g$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionUnit_naturality {M' : ModuleCat.{max uR uS v} Rᵐᵒᵖ}
    (g : M ⟶ M') :
    g ≫ principalScalarExtensionUnit R S f M' =
      principalScalarExtensionUnit R S f M ≫
        (ModuleCat.restrictScalars f.op).map
          ((principalScalarExtension.{uR, uS, v} R S f).map g) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change mk ℤ R M' (rightRegular.{uS, max uR v} S) (g.hom m) (ULift.up 1) =
    (ModuleCat.BalancedTensorRight.tensorMap R S (rightRegular.{uS, max uR v} S) g).hom
      (mk ℤ R M (rightRegular.{uS, max uR v} S) m (ULift.up 1))
  rw [ModuleCat.BalancedTensorRight.tensorMap_mk]

/-- **Scalar extension of a regular-module coefficient map.**

For $f:R\to S$, $M$ a right $R$-module and $m\in M$, let
$h_m:R_R\to M$ be $h_m(x)=mx$. Under $u_f:E_f(R_R)\simeq S_S$,
$E_f(h_m)$ is the map $S_S\to E_f(M)$ sending $1$ to $j_M(m)=m\otimes1$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtension_regularHomFrom (m : M) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (regularHomFrom.{uR, max uS v} R M m) =
      (principalScalarExtensionRegularIso R S f).hom ≫
        regularHomFrom.{uS, max uR v} S
          ((principalScalarExtension.{uR, uS, v} R S f).obj M)
          ((principalScalarExtensionUnit R S f M).hom m) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  have h : (principalScalarExtensionRegularIso R S f).inv ≫
      (principalScalarExtension.{uR, uS, v} R S f).map
        (regularHomFrom.{uR, max uS v} R M m) =
      regularHomFrom.{uS, max uR v} S
        ((principalScalarExtension.{uR, uS, v} R S f).obj M)
        ((principalScalarExtensionUnit R S f M).hom m) := by
    apply (regularHomEquiv S ((principalScalarExtension R S f).obj M)).injective
    change ((principalScalarExtensionRegularIso R S f).inv ≫
      (principalScalarExtension R S f).map (regularHomFrom R M m)).hom (ULift.up 1) =
        (regularHomFrom S ((principalScalarExtension R S f).obj M)
          ((principalScalarExtensionUnit R S f M).hom m)).hom (ULift.up 1)
    rw [regularHomFrom_apply, one_smul]
    change ((principalScalarExtension R S f).map (regularHomFrom R M m)).hom
      ((principalScalarExtensionRegularIso R S f).inv.hom (ULift.up 1)) =
        (principalScalarExtensionUnit R S f M).hom m
    simp only [principalScalarExtensionRegularIso, rightTensorRegularUnitIso,
      rightTensorRegularUnitInv_apply, principalScalarExtension,
      ModuleCat.BalancedTensorRight.tensorFunctor, ModuleCat.BalancedTensorRight.tensorMap_mk,
      regularHomFrom_apply, one_smul, principalScalarExtensionUnit_apply]
  rw [← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end ModuleCat.RegularElement
