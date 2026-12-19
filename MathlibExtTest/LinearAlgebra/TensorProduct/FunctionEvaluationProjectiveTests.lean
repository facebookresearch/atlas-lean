/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationProjective
import Mathlib.Algebra.Algebra.Prod

/-!
# Tensor evaluation with a split coefficient algebra

The first projection `ℤ × ℤ → ℤ` makes the integers a finite projective module over
`ℤ × ℤ`. The functional `n ↦ (n, 0)` and vector `1` give a one-term dual basis.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationProjectiveTests

private abbrev R := ℤ × ℤ

local instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra

private def includeFirst : ℤ →ₗ[R] R where
  toFun n := (n, 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' r n := by
    apply Prod.ext
    · rfl
    · exact (mul_zero r.2).symm

private abbrev project : R →ₗ[R] ℤ := Algebra.linearMap R ℤ

private theorem split : project.comp includeFirst = LinearMap.id := by
  ext n
  rfl

local instance : Module.Projective R ℤ := Module.Projective.of_split includeFirst project split

local instance : Module.Finite R ℤ :=
  Module.Finite.of_surjective project fun n ↦ ⟨includeFirst n, LinearMap.congr_fun split n⟩

-- The second idempotent annihilates the coefficient module but is nonzero in the base ring.
example {ι : Type} : ¬ Nonempty (Module.Basis ι R ℤ) := by
  rintro ⟨basis⟩
  let _ := Module.Free.of_basis basis
  have h : ((0, 1) : R) = 0 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℤ)
    intro n
    change (0 : ℤ) * n = 0 * n
    rfl
  exact one_ne_zero (congrArg Prod.snd h)

private abbrev S : Subalgebra R (Bool → R) := ⊤

private def values (x : Bool) : ℤ := if x then -3 else 2

private def scalarValues : S := ⟨fun x ↦ includeFirst (values x), trivial⟩

private def tensor : S ⊗[R] ℤ := scalarValues ⊗ₜ[R] (1 : ℤ)

private def vectors : Unit → ℤ := fun _ ↦ 1
private def functionals : Unit → ℤ →ₗ[R] R := fun _ ↦ includeFirst

private theorem reconstruction (n : ℤ) : ∑ i : Unit, functionals i n • vectors i = n := by
  rw [Fintype.sum_unique]
  change n * 1 = n
  exact mul_one _

private theorem eval_tensor (x : Bool) : S.tensorEvalPi ℤ tensor x = values x := by
  rw [Subalgebra.tensorEvalPi_apply, tensor, Subalgebra.tensorEval_tmul]
  change values x * 1 = values x
  exact mul_one _

example : S.tensorEvalPi ℤ tensor false = 2 ∧ S.tensorEvalPi ℤ tensor true = -3 :=
  ⟨eval_tensor false, eval_tensor true⟩

example (z : S ⊗[R] ℤ) (h₁ : S.tensorEvalPi ℤ z false = 2)
    (h₂ : S.tensorEvalPi ℤ z true = -3) : z = tensor := by
  apply S.tensorEvalPi_injective_of_finite_projective
  funext x
  cases x <;> rw [eval_tensor]
  · exact h₁
  · exact h₂

private def valuesInRange : (S.tensorEvalPi ℤ).range :=
  ⟨values, (S.mem_tensorEvalPi_range_iff_of_dualBasis vectors functionals reconstruction values).mpr
    (fun _ ↦ trivial)⟩

example : (S.tensorEvalPiDualBasisEquiv vectors functionals reconstruction tensor).val = values :=
  funext eval_tensor

example : (S.tensorEvalPiDualBasisEquiv vectors functionals reconstruction).symm valuesInRange =
    tensor := by
  rw [S.tensorEvalPiDualBasisEquiv_symm_apply, Fintype.sum_unique]
  rfl

end FunctionEvaluationProjectiveTests
