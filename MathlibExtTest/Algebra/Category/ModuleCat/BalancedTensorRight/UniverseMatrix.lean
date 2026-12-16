/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.UniverseLongExact
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NormNum

/-!
# Matrix tensor values across independent module universes

The general constructions retain independent ring, coefficient and input
carrier universes. For the concrete examples, take $R=M_2(\mathbb Z)$, the lifted
right regular module $X$, and the coefficient $R$ with its left $R$-action and
right integral action. Balanced multiplication sends $[x,b]$ to $x^\flat b$.

The two ordered words satisfy

$$
E_{01}E_{10}=E_{00},\qquad E_{10}E_{01}=E_{11}.
$$

Their top-left tensor values are respectively $1$ and $0$. The right integral
action of $3$ and the coefficient map $b\mapsto3b$ both give value $3$ on the
first class. The carrier comparison preserves its value $1$. The final object
evaluates first Tor for this right regular matrix input.

Source: derived here.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped TensorProduct

namespace IndependentCarrierWorlds

universe r s a b z t
variable (R : Type r) (S : Type s) [Ring R] [Ring S]
  (B : Type b) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
  [SMulCommClass R Sᵐᵒᵖ B]

/-- **Tor with independent input and coefficient universes.**

The object $\operatorname{Tor}_{n,h}^R(X,B)$ lies in the enlarged category of right
$S$-modules while the given right module, coefficient and rings retain their independent
carrier universes.

Source: derived here. -/
def actualTorOutput (n : ℕ) (X : ModuleCat.{a} Rᵐᵒᵖ) :
    ModuleCat.{max r a b z} Sᵐᵒᵖ :=
  ModuleCat.BalancedTensorRight.torObjAt.{z, r, s, a, b} R S B n X

/-- **Tor window in an enlarged module category.**

The given short exact sequence determines its six-term Tor window in the working category of
right $S$-modules.

Source: derived here. -/
def actualWindow (n : ℕ) (Q : ShortComplex (ModuleCat.{a} Rᵐᵒᵖ))
    (hQ : Q.ShortExact) : ComposableArrows (ModuleCat.{max r a b z} Sᵐᵒᵖ) 5 :=
  ModuleCat.BalancedTensorRight.torLongSequenceAt.{z, r, s, a, b} R S B n Q hQ

/-- **Exact Tor window for the given sequence.**

The six-term window is exact at its four interior objects by the derived connecting
construction for the given short exact sequence.

Source: derived here. -/
theorem actualWindow_exact (n : ℕ)
    (Q : ShortComplex (ModuleCat.{a} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    (actualWindow.{r, s, a, b, z} R S B n Q hQ).Exact :=
  ModuleCat.BalancedTensorRight.torLongSequenceAt_exact R S B n Q hQ

end IndependentCarrierWorlds

namespace IndependentCarrierMatrixFacade

abbrev R := Matrix (Fin 2) (Fin 2) ℤ

/-- **Opposite integer-ring identification.**

The ring homomorphism $\mathbb Z^{\mathrm{op}}\to\mathbb Z$ sends $m^{\mathrm{op}}$ to $m$ and
supplies the right integral action.

Source: derived here. -/
def integerUnop : ℤᵐᵒᵖ →+* ℤ :=
  (RingHom.id ℤ).fromOpposite (fun x y => show Commute x y from mul_comm x y)

local instance coefficientRightInteger : Module ℤᵐᵒᵖ R := Module.compHom R integerUnop
local instance coefficientRightIntegerSMul : SMul ℤᵐᵒᵖ R := coefficientRightInteger.toSMul
local instance coefficientActions :
    @SMulCommClass R ℤᵐᵒᵖ R (inferInstance : Module R R).toSMul
      coefficientRightInteger.toSMul := by
  refine ⟨?_⟩
  intro r s b
  change r * (integerUnop s • b) = integerUnop s • (r * b)
  exact (LinearMap.mulLeft ℤ r).toAddMonoidHom.map_zsmul (integerUnop s) b

abbrev X : ModuleCat.{1} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ (ULift.{1} Rᵐᵒᵖ)
abbrev original := ModuleCat.BalancedTensorRight.originalTensorObj R ℤ R X
abbrev working := ModuleCat.BalancedTensorRight.tensorObjAt.{2, 0, 0, 1, 0} R ℤ R X

/-- **Underlying matrix of the lifted right input.**

The integral linear map sends a lifted element of the opposite matrix ring to its underlying
matrix.

Source: derived here. -/
def inputDown : X →ₗ[ℤ] R :=
  (MulOpposite.opLinearEquiv ℤ : R ≃ₗ[ℤ] Rᵐᵒᵖ).symm.toLinearMap.comp
    (ULift.moduleEquiv : ULift.{1} Rᵐᵒᵖ ≃ₗ[ℤ] Rᵐᵒᵖ).toLinearMap

/-- **Multiplication on the balanced matrix tensor.**

The balanced class $[x,b]$ is sent to $x^\flat b$, where $x^\flat$ is the underlying matrix of
the lifted right input. Associativity gives $(x^\flat r)b=x^\flat(rb)$.

Source: derived here. -/
def originalValue : original.carrier →ₗ[ℤ] R :=
  TensorProduct.Balanced.lift
    ((LinearMap.mul ℤ R).comp inputDown)
    (fun r q b => by
      change (q.down.unop * r) * b = q.down.unop * (r * b)
      exact mul_assoc _ _ _)

/-- **Ordered value of a pure balanced tensor.**

The multiplication map evaluates the class $[x,b]$ as the ordered matrix product $x^\flat b$.

Source: derived here. -/
theorem originalValue_mk (q : X) (b : R) :
    originalValue (ModuleCat.BalancedTensorRight.originalTensorMk R ℤ R X q b) =
      q.down.unop * b := by
  exact TensorProduct.Balanced.lift_mk _ _ q b

/-- **Matrix multiplication after carrier enlargement.**

Transport the balanced multiplication map through the carrier comparison to evaluate the
tensor in the working module universe.

Source: derived here. -/
def workingValue : working.carrier →ₗ[ℤ] R :=
  originalValue.comp
    (ModuleCat.BalancedTensorRight.tensorUnliftAt.{2, 0, 0, 1, 0} R ℤ R X).toAddMonoidHom.toIntLinearMap

/-- **Ordered value of an enlarged pure tensor.**

Lowering the two enlarged carriers and multiplying gives the same ordered matrix product
$x^\flat b$.

Source: derived here. -/
theorem workingValue_mk (q : X) (b : R) :
    workingValue (TensorProduct.Balanced.mk ℤ R (ULift.{2} X) (ULift.{2} R)
      (ULift.up q) (ULift.up b)) = q.down.unop * b := by
  change originalValue
    (ModuleCat.BalancedTensorRight.tensorUnliftAt.{2, 0, 0, 1, 0} R ℤ R X
      (TensorProduct.Balanced.mk ℤ R (ULift.{2} X) (ULift.{2} R)
        (ULift.up q) (ULift.up b))) = _
  have h := ModuleCat.BalancedTensorRight.tensorUnliftAt_mk.{2, 0, 0, 1, 0}
    R ℤ R X (ULift.up q) (ULift.up b)
  exact (congrArg originalValue h).trans (originalValue_mk q b)

abbrev e01 : R := fun i j => if i = 0 ∧ j = 1 then 1 else 0
abbrev e10 : R := fun i j => if i = 1 ∧ j = 0 then 1 else 0
abbrev pure01_10 : working :=
  TensorProduct.Balanced.mk ℤ R (ULift.{2} X) (ULift.{2} R)
    (ULift.up (ULift.up (op e01))) (ULift.up e10)

/-- **Nonzero ordered matrix tensor value.**

The class represented by $E_{01}\otimes_R E_{10}$ has top-left multiplication value $1$, since
$E_{01}E_{10}=E_{00}$.

Source: derived here. -/
theorem ordered_value_one : workingValue pure01_10 0 0 = 1 := by
  rw [workingValue_mk]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.ofNat_apply, Fin.sum_univ_two]

/-- **Reversed matrix tensor value.**

The class represented by $E_{10}\otimes_R E_{01}$ has top-left multiplication value $0$, since
$E_{10}E_{01}=E_{11}$.

Source: derived here. -/
theorem reversed_value_zero :
    workingValue (TensorProduct.Balanced.mk ℤ R (ULift.{2} X) (ULift.{2} R)
      (ULift.up (ULift.up (op e10))) (ULift.up e01)) 0 0 = 0 := by
  rw [workingValue_mk]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.ofNat_apply, Fin.sum_univ_two]

/-- **Integral action on the ordered tensor.**

The right integral action of $3$ sends the top-left multiplication value of the ordered class
from $1$ to $3$.

Source: derived here. -/
theorem outer_value_three : workingValue ((op (3 : ℤ)) • pure01_10) 0 0 = 3 := by
  change workingValue (TensorProduct.Balanced.rightAction ℤ R ℤ
    (ULift.{2} X) (ULift.{2} R) (op 3) pure01_10) 0 0 = 3
  rw [TensorProduct.Balanced.rightAction_mk, workingValue_mk]
  change ((3 : ℤ) • e10) 1 0 = 3
  norm_num [Matrix.smul_apply, e10]

/-- **Tripling of the matrix coefficient.**

The coefficient homomorphism $b\mapsto3b$ is linear over the matrix ring because integral
multiples commute with its left action.

Source: derived here. -/
def tripleCoefficient : R →ₗ[R] R := (3 : ℕ) • (LinearMap.id : R →ₗ[R] R)

/-- **Right integral compatibility of tripling.**

The coefficient map $b\mapsto3b$ commutes with the right integral action.

Source: derived here. -/
theorem tripleCoefficient_outer (s : ℤᵐᵒᵖ) (r : R) :
    tripleCoefficient (s • r) = s • tripleCoefficient r := by
  change tripleCoefficient (integerUnop s • r) = integerUnop s • tripleCoefficient r
  exact tripleCoefficient.toAddMonoidHom.map_zsmul (integerUnop s) r

/-- **Tripled coefficient value of the ordered class.**

Applying the tensor coefficient transformation induced by $b\mapsto3b$ gives top-left
multiplication value $3$ on the ordered class.

Source: derived here. -/
theorem coefficient_value_three :
    workingValue
      (((ModuleCat.BalancedTensorRight.tensorCoefficientTransformationAt.{2, 0, 0, 1, 0}
        R ℤ R R tripleCoefficient tripleCoefficient_outer).app X).hom pure01_10) 0 0 = 3 := by
  rw [ModuleCat.BalancedTensorRight.tensorCoefficientTransformationAt_mk, workingValue_mk]
  norm_num [tripleCoefficient, e01, e10, Matrix.mul_apply, Matrix.ofNat_apply, Fin.sum_univ_two]

/-- **Ordered value under a carrier comparison.**

After the canonical comparison between working module universes, the same ordered balanced
class has top-left multiplication value $1$.

Source: derived here. -/
theorem height_value_one :
    workingValue
      (((ModuleCat.BalancedTensorRight.tensorHeightFacadeIsoAt.{2, 1, 0, 0, 1, 0}
        R ℤ R).hom.app X).hom
        (ULift.up (TensorProduct.Balanced.mk ℤ R (ULift.{1} X) (ULift.{1} R)
          (ULift.up (ULift.up (op e01))) (ULift.up e10)))) 0 0 = 1 := by
  rw [ModuleCat.BalancedTensorRight.tensorHeightFacadeIsoAt_hom_mk, workingValue_mk]
  norm_num [e01, e10, Matrix.mul_apply, Matrix.ofNat_apply, Fin.sum_univ_two]

/-- **First Tor object for the regular matrix input.**

Evaluate $\operatorname{Tor}_{1,h}^R(X,R)$ for the lifted right regular module over
$R=M_2(\mathbb Z)$, with the right integral coefficient action.

Source: derived here. -/
def actualTor : ModuleCat.{2} ℤᵐᵒᵖ :=
  ModuleCat.BalancedTensorRight.torObjAt.{2, 0, 0, 1, 0} R ℤ R 1 X

end IndependentCarrierMatrixFacade
