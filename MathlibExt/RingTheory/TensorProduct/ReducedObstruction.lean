/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A nonreduced tensor product of domains

Take the base `ℤ[T]` and the two algebras `ℤ` and `ℤ[X]`, with `T` acting as zero and
as `X²`, respectively. All three rings are domains, but the tensor product contains
the nonzero square-zero element `1 ⊗ X`. It is detected by evaluation at the generator
of the integer dual numbers. In fact, the tensor product is isomorphic to the dual numbers,
with inverse given by the square-zero lift of `1 ⊗ X`. Thus, even over a reduced base, reducing
both tensor factors does not in general remove the need to reduce the tensor product.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace Algebra.TensorProduct.ReducedObstruction

/-- The action of the base polynomial ring on `ℤ` by evaluation at zero. -/
@[instance_reducible]
def zeroAction : Algebra (Polynomial ℤ) ℤ := (Polynomial.aeval (0 : ℤ)).toRingHom.toAlgebra

/-- The polynomial factor `ℤ[X]`, with its one variable indexed by `Unit`. -/
abbrev Factor := MvPolynomial Unit ℤ

/-- The action of the base polynomial ring on the polynomial factor by substitution of `X²`. -/
@[instance_reducible]
def quadraticAction : Algebra (Polynomial ℤ) Factor :=
  (Polynomial.aeval (MvPolynomial.X () ^ 2 : Factor)).toRingHom.toAlgebra

attribute [local instance 2000] zeroAction quadraticAction

local instance (priority := 3000) : Module (Polynomial ℤ) ℤ := zeroAction.toModule
local instance (priority := 3000) : Module (Polynomial ℤ) Factor := quadraticAction.toModule

/-- The tensor product over `ℤ[T]` of the specified two algebras. -/
abbrev Tensor := ℤ ⊗[Polynomial ℤ] Factor

instance : CommRing Tensor :=
  @Algebra.TensorProduct.instCommRing (Polynomial ℤ) ℤ Factor _ _ zeroAction _ quadraticAction

/-- The generator of the integer dual numbers. -/
def epsilon : DualNumber ℤ := TrivSqZeroExt.inr 1

private theorem epsilon_sq : epsilon ^ 2 = 0 := by
  rw [pow_two]
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

@[instance_reducible]
private def dualAction : Algebra (Polynomial ℤ) (DualNumber ℤ) :=
  ((algebraMap ℤ (DualNumber ℤ)).comp (Polynomial.aeval (0 : ℤ)).toRingHom).toAlgebra

attribute [local instance] dualAction

private def polynomialEval : Factor →ₐ[ℤ] DualNumber ℤ := MvPolynomial.aeval (fun _ ↦ epsilon)

private theorem eval_epsilon_comp :
    polynomialEval.comp (Polynomial.aeval (MvPolynomial.X () ^ 2 : Factor)) =
      (Algebra.ofId ℤ (DualNumber ℤ)).comp (Polynomial.aeval (0 : ℤ)) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, aeval_X, map_pow, polynomialEval, MvPolynomial.aeval_X,
    epsilon_sq, map_zero]

private def evalEpsilon : Factor →ₐ[Polynomial ℤ] DualNumber ℤ :=
  { polynomialEval.toRingHom with
    commutes' := fun p ↦ DFunLike.congr_fun eval_epsilon_comp p }

private instance : @IsScalarTower (Polynomial ℤ) ℤ (DualNumber ℤ)
    zeroAction.toSMul (inferInstance : Algebra ℤ (DualNumber ℤ)).toSMul dualAction.toSMul :=
  IsScalarTower.of_algebraMap_eq' (R := Polynomial ℤ) (S := ℤ) (A := DualNumber ℤ) rfl

private abbrev evalConstant : ℤ →ₐ[ℤ] DualNumber ℤ := Algebra.ofId ℤ (DualNumber ℤ)

/-- The balanced tensor map evaluating the polynomial factor at the dual-number generator. -/
@[no_expose]
def toDual : Tensor →ₐ[ℤ] DualNumber ℤ :=
  Algebra.TensorProduct.lift evalConstant evalEpsilon (fun _ _ ↦ Commute.all _ _)

/-- On pure tensors, the map multiplies the integer by the evaluation of the polynomial. -/
@[simp]
theorem toDual_tmul (a : ℤ) (b : Factor) :
    toDual (a ⊗ₜ[Polynomial ℤ] b) =
      algebraMap ℤ (DualNumber ℤ) a * MvPolynomial.aeval (fun _ : Unit ↦ epsilon) b := by
  unfold toDual
  exact Algebra.TensorProduct.lift_tmul evalConstant evalEpsilon _ a b

/-- The pure tensor `1 ⊗ X`. -/
def tensorX : Tensor := 1 ⊗ₜ[Polynomial ℤ] MvPolynomial.X ()

/-- The square vanishes because the two base actions identify `1 ⊗ X²` with `0 ⊗ 1`. -/
theorem tensorX_sq : tensorX ^ 2 = 0 := by
  rw [tensorX, pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_two]
  have h := Algebra.TensorProduct.tmul_one_eq_one_tmul
    (R := Polynomial ℤ) (A := ℤ) (B := Factor) (X : Polynomial ℤ)
  have hl : (algebraMap (Polynomial ℤ) ℤ) X = 0 := Polynomial.aeval_X _
  have hr : algebraMap (Polynomial ℤ) Factor X = MvPolynomial.X () ^ 2 :=
    Polynomial.aeval_X _
  rw [hl, hr, _root_.TensorProduct.zero_tmul] at h
  exact h.symm

/-- The generator has the expected nonzero readback in the dual numbers. -/
@[simp]
theorem toDual_tensorX : toDual tensorX = epsilon := by
  simp [tensorX]

/-- The square-zero tensor is nonzero, as its image has infinitesimal coefficient one. -/
theorem tensorX_ne_zero : tensorX ≠ 0 := by
  intro h
  have hz : epsilon = 0 := toDual_tensorX.symm.trans ((congrArg toDual h).trans (map_zero toDual))
  exact one_ne_zero (congrArg (fun a : DualNumber ℤ ↦ a.snd) hz)

/-- The tensor product of these two domains over the domain `ℤ[T]` is not reduced. -/
theorem not_isReduced_tensor : ¬ IsReduced Tensor := by
  intro h
  let := h
  have hn : IsNilpotent tensorX := ⟨2, tensorX_sq⟩
  exact tensorX_ne_zero (isNilpotent_iff_eq_zero.mp hn)

/-- The dual-number map sending the infinitesimal generator to `1 ⊗ X`. -/
@[no_expose]
def fromDual : DualNumber ℤ →ₐ[ℤ] Tensor :=
  TrivSqZeroExt.liftEquivOfComm ⟨LinearMap.toSpanSingleton ℤ Tensor tensorX, fun a b ↦ by
    change (a • tensorX) * (b • tensorX) = 0
    rw [Algebra.smul_def, Algebra.smul_def, mul_mul_mul_comm, ← pow_two, tensorX_sq, mul_zero]⟩

/-- The reverse map sends the infinitesimal generator to the pure tensor generator. -/
@[simp]
theorem fromDual_epsilon : fromDual epsilon = tensorX := by
  unfold epsilon fromDual
  rw [TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_apply_inr]
  exact one_smul _ _

private theorem fromDual_inr (a : ℤ) : fromDual (TrivSqZeroExt.inr a) = a • tensorX := by
  unfold fromDual
  rw [TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_apply_inr]
  rfl

private def rightInclusion : Factor →ₐ[ℤ] Tensor :=
  (Algebra.TensorProduct.includeRight : Factor →ₐ[Polynomial ℤ] Tensor).restrictScalars ℤ

private theorem fromDual_toDual : fromDual.comp toDual = AlgHom.id ℤ Tensor := by
  have hr : (fromDual.comp toDual).comp rightInclusion = rightInclusion := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    change fromDual (toDual tensorX) = tensorX
    rw [toDual_tensorX, fromDual_epsilon]
  apply Algebra.TensorProduct.ext'
  intro a b
  have hb := DFunLike.congr_fun hr b
  change (fromDual.comp toDual) (1 ⊗ₜ[Polynomial ℤ] b) = 1 ⊗ₜ[Polynomial ℤ] b at hb
  have ht : a ⊗ₜ[Polynomial ℤ] b = a • ((1 : ℤ) ⊗ₜ[Polynomial ℤ] b : Tensor) := by
    change a ⊗ₜ[Polynomial ℤ] b = (a • (1 : ℤ)) ⊗ₜ[Polynomial ℤ] b
    rw [smul_eq_mul, mul_one]
  rw [ht, map_smul, hb, AlgHom.id_apply]

private theorem toDual_fromDual : toDual.comp fromDual = AlgHom.id ℤ (DualNumber ℤ) := by
  apply TrivSqZeroExt.algHom_ext
  intro a
  change toDual (fromDual (TrivSqZeroExt.inr a)) = TrivSqZeroExt.inr a
  rw [fromDual_inr, map_smul toDual, toDual_tensorX]
  rw [epsilon, ← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]

/-- The tensor product is the integer dual-number algebra, with `1 ⊗ X` mapping to `ε`. -/
@[no_expose]
def tensorEquivDual : Tensor ≃ₐ[ℤ] DualNumber ℤ :=
  AlgEquiv.ofAlgHom toDual fromDual toDual_fromDual fromDual_toDual

/-- The forward isomorphism evaluates a pure tensor in the dual-number algebra. -/
@[simp]
theorem tensorEquivDual_tmul (a : ℤ) (b : Factor) :
    tensorEquivDual (a ⊗ₜ[Polynomial ℤ] b) =
      algebraMap ℤ (DualNumber ℤ) a * MvPolynomial.aeval (fun _ : Unit ↦ epsilon) b :=
  toDual_tmul a b

/-- The inverse sends a dual number to its constant tensor plus its infinitesimal tensor. -/
theorem tensorEquivDual_symm_apply (a : DualNumber ℤ) :
    tensorEquivDual.symm a = (a.fst ⊗ₜ[Polynomial ℤ] (1 : Factor)) + a.snd • tensorX := by
  change fromDual a = _
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a]
  rw [map_add, fromDual_inr]
  exact congrArg (· + a.snd • tensorX) (fromDual.commutes a.fst)

end Algebra.TensorProduct.ReducedObstruction
