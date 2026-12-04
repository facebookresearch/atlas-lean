/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import MathlibExt.NumberTheory.Padics.PrimeDivisorsOfValues

/-!
# Embedding number fields into p-adic fields

The proof is adapted from the Formal-Math repository's formalization of Bo-Hae Im and Michael Larsen,
*Open conditions for infinite multiplicity eigenvalues on elliptic curves* (2005), arXiv:math/0503156v1.
-/

open scoped nonZeroDivisors

namespace NumberField

/-- Every number field embeds into `ℚ_[p]` for some prime `p` that does not divide a prescribed
nonzero integer. -/
public theorem exists_padic_embedding_avoiding (K : Type*) [Field K] [NumberField K]
    (D : ℤ) (hD : D ≠ 0) :
    ∃ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ D ∧
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (K →+* ℚ_[p]) := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f := minpoly ℚ pb.gen
  let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  obtain ⟨c, hc, hF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hF' : F.map (algebraMap ℤ ℚ) = Polynomial.C (c : ℚ) * f := by
    simpa only [F, zsmul_eq_mul, Polynomial.C_eq_intCast] using hF
  have hdeg : F.natDegree ≠ 0 := by
    have h := congrArg Polynomial.natDegree hF'
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul hcQ] at h
    rw [h]
    exact (minpoly.natDegree_pos pb.isIntegral_gen).ne'
  have hsep : (F.map (algebraMap ℤ ℚ)).Separable := by
    rw [hF']
    exact Polynomial.Separable.unit_mul
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcQ))
      (Algebra.IsSeparable.isSeparable ℚ pb.gen)
  obtain ⟨p, hp, hpD, z, hz⟩ := F.exists_padicInt_root_avoiding hdeg hsep D hD
  let : Fact p.Prime := ⟨hp⟩
  have hz' : F.aeval (z : ℚ_[p]) = 0 := by
    rw [← PadicInt.algebraMap_apply, Polynomial.aeval_algebraMap_apply, hz, map_zero]
  have hr : f.aeval (z : ℚ_[p]) = 0 := by
    have h := congrArg (Polynomial.aeval (z : ℚ_[p])) hF'
    simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap,
      hz'] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hc0)
  exact ⟨p, hp, hpD, ⟨(pb.lift (z : ℚ_[p]) hr).toRingHom⟩⟩

end NumberField
