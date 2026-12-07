/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.TensorProductFiniteActiveFactors
import Mathlib.Algebra.Polynomial.Basis

/-! Infinite index families of `ℕ`-modules with respectively finitely and infinitely many
nontrivial factors. The zero factors are retained in the native product. -/

open scoped TensorProduct

noncomputable section

namespace TensorProductFiniteActiveFactorsTests

private abbrev P := Polynomial ℕ
private abbrev basis := Polynomial.basisMonomials ℕ

private abbrev Sparse : ℕ → Type
  | 0 => ℕ
  | 1 => PUnit
  | 2 => ℕ
  | _ + 3 => PUnit

private instance (i : ℕ) : AddCommMonoid (Sparse i) := by
  rcases i with _ | _ | _ | i <;> unfold Sparse <;> infer_instance

private def first : (i : ℕ) → Sparse i
  | 0 => 4
  | 1 => PUnit.unit
  | 2 => 0
  | _ + 3 => PUnit.unit

private def second : (i : ℕ) → Sparse i
  | 0 => 0
  | 1 => PUnit.unit
  | 2 => 11
  | _ + 3 => PUnit.unit

private abbrev sparseMap := TensorProduct.piRightHom ℕ ℕ P Sparse
private def supplied : P ⊗[ℕ] (∀ i, Sparse i) :=
  basis 4 ⊗ₜ[ℕ] first + basis 9 ⊗ₜ[ℕ] second
private def sparseOutput (i : ℕ) : P ⊗[ℕ] Sparse i :=
  basis 4 ⊗ₜ[ℕ] first i + basis 9 ⊗ₜ[ℕ] second i

/-- The two prescribed nonzero blocks have a directly evaluated native preimage. -/
example : sparseMap supplied = sparseOutput := by
  simp only [supplied, map_add, TensorProduct.piRightHom_tmul, Pi.add_def]
  rfl

example :
    TensorProduct.equivFinsuppOfBasisLeft basis (sparseMap supplied 0) 4 = (4 : ℕ) ∧
    TensorProduct.equivFinsuppOfBasisLeft basis (sparseMap supplied 2) 9 = (11 : ℕ) := by
  simp only [supplied, map_add, Pi.add_apply, TensorProduct.piRightHom_tmul, Finsupp.add_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self_apply]
  decide

private theorem finite_active_sparse : {i : ℕ | Nontrivial (Sparse i)}.Finite := by
  apply (Finset.finite_toSet ({0, 2} : Finset ℕ)).subset
  intro i hi
  rcases i with _ | _ | _ | i
  · decide
  · exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit) hi).elim
  · decide
  · exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit) hi).elim

example : Function.Surjective sparseMap :=
  (TensorProduct.surjective_piRightHom_iff_finite_basis_or_finite_nontrivial_factors basis
    Sparse).mpr (Or.inr finite_active_sparse)

private abbrev Mixed : ℕ ⊕ ℕ → Type
  | .inl _ => ℕ
  | .inr _ => PUnit

private instance (i : ℕ ⊕ ℕ) : AddCommMonoid (Mixed i) := by
  cases i <;> unfold Mixed <;> infer_instance

private abbrev mixedMap := TensorProduct.piRightHom ℕ ℕ P Mixed
private def prescribed : (i : ℕ ⊕ ℕ) → P ⊗[ℕ] Mixed i
  | .inl i => ((Polynomial.X : P) ^ (2 * i + 1)) ⊗ₜ[ℕ] (i + 2)
  | .inr _ => 0

private theorem prescribedCoeff (i : ℕ) :
    TensorProduct.equivFinsuppOfBasisLeft basis (prescribed (.inl i)) (2 * i + 1) = i + 2 := by
  change TensorProduct.equivFinsuppOfBasisLeft basis
    (((Polynomial.X : P) ^ (2 * i + 1)) ⊗ₜ[ℕ] (i + 2)) (2 * i + 1) = _
  have hb : (Polynomial.X : P) ^ (2 * i + 1) = basis (2 * i + 1) :=
    Polynomial.X_pow_eq_monomial _
  rw [hb, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul]

/-- The infinitely many nonzero weights in the left summand cannot come from a native input. -/
example : prescribed ∉ mixedMap.range := by
  rintro ⟨z, hz⟩
  let c := TensorProduct.equivFinsuppOfBasisLeft basis z
  let i := c.support.sup id + 1
  have hout : 2 * i + 1 ∉ c.support := by
    intro h
    have hle := Finset.le_sup (f := id) h
    change 2 * i + 1 ≤ c.support.sup id at hle
    dsimp [i] at hle
    omega
  let read : (P ⊗[ℕ] (∀ i, Mixed i)) →ₗ[ℕ] ℕ :=
    (Finsupp.lapply (2 * i + 1)).comp
      ((TensorProduct.equivFinsuppOfBasisLeft basis).toLinearMap.comp
        ((LinearMap.proj (.inl i)).comp mixedMap))
  have hzsum : z = ∑ j ∈ c.support, basis j ⊗ₜ[ℕ] c j := by
    change z = c.sum (fun j v ↦ basis j ⊗ₜ[ℕ] v)
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact (LinearEquiv.symm_apply_apply _ _).symm
  have hzero : read z = 0 := by
    rw [hzsum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    change TensorProduct.equivFinsuppOfBasisLeft basis
      (mixedMap (basis j ⊗ₜ[ℕ] c j) (.inl i)) (2 * i + 1) = 0
    have hne : j ≠ 2 * i + 1 := fun h ↦ hout (h ▸ hj)
    simp only [TensorProduct.piRightHom_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self_apply,
      ite_eq_right hne]
    exact zero_smul ℕ _
  change TensorProduct.equivFinsuppOfBasisLeft basis (mixedMap z (.inl i)) (2 * i + 1) = 0 at hzero
  rw [hz, prescribedCoeff] at hzero
  exact (Nat.succ_ne_zero (i + 1)) hzero

end TensorProductFiniteActiveFactorsTests
