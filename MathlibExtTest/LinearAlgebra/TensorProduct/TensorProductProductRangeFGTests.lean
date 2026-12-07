/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic
import MathlibExt.LinearAlgebra.TensorProduct.TensorProductProductRangeFG

/-!
# Bounded and unbounded polynomial families with torsion coefficients

Over `ℤ`, polynomials with coefficients in `ZMod 5` have nonzero torsion. A fixed cyclic
submodule of polynomials supported in degree one supplies a family with unequal tensor
components. The family of all powers of `X` has no tensor preimage: a finite tensor sum
cannot use left terms with unbounded degree.
-/

open scoped TensorProduct
open TensorProduct

noncomputable section

namespace TensorProductProductRangeFGTests

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

private abbrev K := ZMod 5
private abbrev U := Polynomial K
private abbrev factor := fun _ : ℕ ↦ ℤ
private abbrev comparison := piRightHom ℤ ℤ U factor
private abbrev coeff (n : ℕ) : U →ₗ[ℤ] K := (Polynomial.lcoeff K n).restrictScalars ℤ
private abbrev P : Submodule ℤ U := Submodule.span ℤ {(Polynomial.X : U)}
private def generator : P :=
  ⟨Polynomial.X, Submodule.subset_span (Set.mem_singleton _)⟩

example : (Polynomial.X : U) ≠ 0 ∧ (5 : ℤ) • (Polynomial.X : U) = 0 := by
  refine ⟨Polynomial.X_ne_zero, ?_⟩
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  change coeff n ((5 : ℤ) • (Polynomial.X : U)) = coeff n (0 : U)
  rw [map_smul, map_zero, zsmul_eq_mul]
  rw [show ((5 : ℤ) : K) = 0 by decide, zero_mul]

example : (1 : U) ∉ P := by
  have h : P ≤ (coeff 0).ker := Submodule.span_le.mpr (by
    intro p hp
    have he : p = (Polynomial.X : U) := hp
    rw [he]
    apply LinearMap.mem_ker.mpr
    simp [coeff])
  intro hp
  have hz := LinearMap.mem_ker.mp (h hp)
  have ho : coeff 0 (1 : U) = 1 := by simp [coeff]
  exact one_ne_zero (ho.symm.trans hz)

private def scalars (i : ℕ) : ℤ := if i = 0 then 2 else 4
private def bounded (i : ℕ) : U ⊗[ℤ] ℤ :=
  (TensorProduct.rid ℤ U).symm (scalars i • (Polynomial.X : U))
private def supplied : U ⊗[ℤ] (∀ i, factor i) := (Polynomial.X : U) ⊗ₜ[ℤ] scalars
private def localLift (i : ℕ) : P ⊗[ℤ] ℤ := generator ⊗ₜ[ℤ] scalars i

private theorem supplied_read : comparison supplied = bounded := by
  funext i
  apply (TensorProduct.rid ℤ U).injective
  rw [supplied, piRightHom_tmul, rid_tmul, bounded, LinearEquiv.apply_symm_apply]

private theorem local_read (i : ℕ) : (P.subtype.rTensor ℤ) (localLift i) = bounded i := by
  apply (TensorProduct.rid ℤ U).injective
  rw [localLift, LinearMap.rTensor_tmul, rid_tmul, bounded, LinearEquiv.apply_symm_apply]
  rfl

private theorem bounded_coeff (i : ℕ) : coeff 1 (TensorProduct.rid ℤ U (bounded i)) =
    (scalars i : K) := by
  rw [bounded, LinearEquiv.apply_symm_apply, map_smul]
  have h : coeff 1 (Polynomial.X : U) = 1 := by simp [coeff]
  rw [h, zsmul_eq_mul, mul_one]

/-- The supplied global preimage has distinct, nonzero component readbacks. -/
example : coeff 1 (TensorProduct.rid ℤ U (comparison supplied 0)) = 2 ∧
    coeff 1 (TensorProduct.rid ℤ U (comparison supplied 1)) = 4 := by
  rw [supplied_read]
  exact ⟨bounded_coeff 0, bounded_coeff 1⟩

/-- The two supplied lifts through the cyclic submodule are unequal. -/
example : localLift 0 ≠ localLift 1 := by
  intro h
  have h' := congrArg (fun z ↦ coeff 1 (TensorProduct.rid ℤ U ((P.subtype.rTensor ℤ) z))) h
  rw [local_read, local_read, bounded_coeff, bounded_coeff] at h'
  exact (by decide : (2 : K) ≠ 4) h'

example : bounded ∈ comparison.range :=
  (mem_range_piRightHom_iff_exists_fg_submodule factor bounded).mpr
    ⟨P, Submodule.fg_span_singleton _, fun i ↦ ⟨localLift i, local_read i⟩⟩

private def unbounded (i : ℕ) : U ⊗[ℤ] ℤ := (Polynomial.X ^ i : U) ⊗ₜ[ℤ] (1 : ℤ)

/-- No finite set of left tensor terms can have a nonzero coefficient at every degree. -/
example : unbounded ∉ comparison.range := by
  classical
  rintro ⟨z, hz⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let degrees := s.biUnion (fun p ↦ p.1.support)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset degrees
  have he := congrArg (fun y : ∀ i, U ⊗[ℤ] factor i ↦ TensorProduct.rid ℤ U (y j)) hz
  rw [hs] at he
  simp only [map_sum, Finset.sum_apply, piRightHom_tmul, rid_tmul, unbounded, one_smul] at he
  have hc := congrArg (coeff j) he
  simp only [map_sum, map_smul] at hc
  have hzero : (∑ p ∈ s, p.2 j • coeff j p.1) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hn : j ∉ p.1.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
    have h : coeff j p.1 = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h, smul_zero]
  have hone : coeff j (Polynomial.X ^ j : U) = 1 := Polynomial.coeff_X_pow_self j
  rw [hzero, hone] at hc
  exact zero_ne_one hc

end TensorProductProductRangeFGTests
