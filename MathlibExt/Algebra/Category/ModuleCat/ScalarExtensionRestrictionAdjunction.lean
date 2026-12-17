/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtensionUnit
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
**Right scalar extension and its restriction adjoint.**

For a ring homomorphism $f:R\to S$, the existing tensor–Hom adjunction for
$E_f(M)=M\otimes_R S$ has right adjoint $G_f(C)=\operatorname{Hom}_S(S_S,C)$.
Evaluation at $1$ identifies $G_f(C)$ with restriction of the right $S$-module $C$
along $f$. Its inverse sends $c$ to $s\mapsto cs$.

Thus $E_f$ is left adjoint to scalar restriction for arbitrary rings.
Restriction preserves epimorphisms, so the adjunction proves that $E_f$
preserves projective objects, without a flatness assumption.
This does not assert preservation of exact augmented resolutions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Hom right adjoint specialized to scalar extension.**

For $f:R\to S$ and a right $S$-module $C$, put $G_f(C)=\operatorname{Hom}_S(S_S,C)$.
Its right $R$-action is $(h\cdot r)(s)=h(f(r)s)$.

Source: derived here.
-/
def principalScalarHomFunctor :
    ModuleCat.{max uR uS v} Sᵐᵒᵖ ⥤ ModuleCat.{max uR uS v} Rᵐᵒᵖ :=
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  ModuleCat.BalancedTensorRight.homFunctor R S (rightRegular.{uS, max uR v} S)

/-- **Additive regular Hom evaluation.**

For $f:R\to S$ and a right $S$-module $C$, evaluation $h\mapsto h(1)$
gives an additive equivalence $G_f(C)\simeq C$. Its inverse is $c\mapsto(s\mapsto cs)$.

Source: derived here.
-/
def principalScalarHomEvaluation (C : ModuleCat.{max uR uS v} Sᵐᵒᵖ) :
    (principalScalarHomFunctor.{uR, uS, v} R S f).obj C ≃+
      (ModuleCat.restrictScalars f.op).obj C :=
  (ModuleCat.homAddEquiv (M := rightRegular.{uS, max uR v} S) (N := C)).symm.trans
    (regularHomEquiv.{uS, max uR v} S C)

/-- **Right-linearity of the scalar Hom evaluation.**

For $f:R\to S$ and a right $S$-module $C$, evaluation at $1$ gives a right
$R$-linear equivalence $G_f(C)\simeq U_f(C)$, where $U_f$ is scalar restriction.
The equality $f(r)1=1f(r)$ identifies the two scalar actions at the unit.

Source: derived here.
-/
def principalScalarHomRestrictionLinearEquiv (C : ModuleCat.{max uR uS v} Sᵐᵒᵖ) :
    (principalScalarHomFunctor.{uR, uS, v} R S f).obj C ≃ₗ[Rᵐᵒᵖ]
      (ModuleCat.restrictScalars f.op).obj C := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  refine { principalScalarHomEvaluation R S f C with map_smul' := ?_ }
  intro t h
  change (t • h) (ULift.up 1) = f.op t • h (ULift.up 1)
  rw [ModuleCat.BalancedTensorRight.homObj_smul_apply]
  have hu : t.unop • (ULift.up 1 : rightRegular.{uS, max uR v} S) =
      f.op t • (ULift.up 1 : rightRegular.{uS, max uR v} S) := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    change f t.unop * 1 = 1 * f t.unop
    simp only [mul_one, one_mul]
  rw [hu, h.map_smul]

/-- **Hom evaluation formula.**

For $f:R\to S$, a right $S$-module $C$ and $h:S_S\to C$,
the right-$R$ linear evaluation sends $h$ to $h(1)$.

Source: derived here.
-/
theorem principalScalarHomRestrictionLinearEquiv_apply
    (C : ModuleCat.{max uR uS v} Sᵐᵒᵖ)
    (h : (principalScalarHomFunctor.{uR, uS, v} R S f).obj C) :
    principalScalarHomRestrictionLinearEquiv R S f C h = h (ULift.up 1) := rfl

/-- **Inverse regular Hom evaluation formula.**

For $f:R\to S$, a right $S$-module $C$, $c\in C$ and $s\in S_S$,
the inverse evaluation is the right-linear map $s\mapsto cs$.

Source: derived here.
-/
theorem principalScalarHomRestrictionLinearEquiv_symm_apply
    (C : ModuleCat.{max uR uS v} Sᵐᵒᵖ)
    (c : (ModuleCat.restrictScalars f.op).obj C) (s : rightRegular.{uS, max uR v} S) :
    (principalScalarHomRestrictionLinearEquiv R S f C).symm c s = s.down • (c : C) :=
  regularHomFrom_apply S C c s

/-- **Natural identification of Hom with scalar restriction.**

For $f:R\to S$, evaluation at $1$ identifies the Hom right adjoint
$G_f$ with restriction $U_f$ as functors on right $S$-modules.
The identification commutes with every right $S$-linear coefficient map.

Source: derived here.
-/
def principalScalarHomRestrictionIso :
    principalScalarHomFunctor.{uR, uS, v} R S f ≅ ModuleCat.restrictScalars f.op :=
  NatIso.ofComponents
    (fun C => (principalScalarHomRestrictionLinearEquiv R S f C).toModuleIso)
    (by
      intro C C' g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro h
      change g.hom (h (ULift.up 1)) = g.hom (h (ULift.up 1))
      rfl)

/-- **Extension–restriction adjunction for arbitrary rings.**

For a ring homomorphism $f:R\to S$, the right-module scalar extension
$E_f(M)=M\otimes_R S$ is left adjoint to scalar restriction $U_f$.
This adjunction is obtained from the tensor–Hom adjunction by evaluation at $1$.

Source: derived here.
-/
def principalScalarExtensionRestrictionAdjunction :
    principalScalarExtension.{uR, uS, v} R S f ⊣ ModuleCat.restrictScalars f.op := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  exact (ModuleCat.BalancedTensorRight.tensorAdjunction R S
      (rightRegular.{uS, max uR v} S)).ofNatIsoRight
    (principalScalarHomRestrictionIso R S f)

/-- **Coefficient unit of the extension–restriction adjunction.**

For $f:R\to S$ and a right $R$-module $M$, the unit of $E_f\dashv U_f$
is the right-linear map $j_M(m)=m\otimes1$.

Source: derived here.
-/
theorem principalScalarExtensionRestrictionAdjunction_unit
    (M : ModuleCat.{max uR uS v} Rᵐᵒᵖ) :
    (principalScalarExtensionRestrictionAdjunction.{uR, uS, v} R S f).unit.app M =
      principalScalarExtensionUnit R S f M := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  rw [← (principalScalarExtensionRestrictionAdjunction R S f).homEquiv_id M]
  rw [principalScalarExtensionRestrictionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (ModuleCat.BalancedTensorRight.tensorHomEquiv R S
    (rightRegular.{uS, max uR v} S) M ((principalScalarExtension R S f).obj M)
      (𝟙 _)).hom m (ULift.up 1) = (principalScalarExtensionUnit R S f M).hom m
  rw [ModuleCat.BalancedTensorRight.tensorHomEquiv_apply]
  change TensorProduct.Balanced.mk ℤ R M (rightRegular.{uS, max uR v} S) m
    (ULift.up 1) = (principalScalarExtensionUnit R S f M).hom m
  exact (principalScalarExtensionUnit_apply R S f M m).symm

/-- **Preservation of projective objects by right scalar extension.**

For $f:R\to S$, $E_f(M)=M\otimes_R S$ sends every projective right $R$-module
to a projective right $S$-module. Scalar restriction preserves epimorphisms,
so this follows from the extension–restriction adjunction without flatness.

Source: derived here.
-/
instance principalScalarExtension_preservesProjectiveObjects :
    (principalScalarExtension.{uR, uS, v} R S f).PreservesProjectiveObjects where
  projective_obj {M} hM :=
    (principalScalarExtensionRestrictionAdjunction R S f).map_projective M hM

end ModuleCat.RegularElement
