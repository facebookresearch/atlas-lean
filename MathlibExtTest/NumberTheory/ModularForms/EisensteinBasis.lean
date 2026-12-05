/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinBasis

open MetaMathlibExt MetaMathlibExt.EisensteinBasis MetaMathlibExt.EisensteinHecke

-- The decomposition into cusp forms and Eisenstein series, as a hypothesis.
#check @EisensteinBasis

namespace EisensteinBasisTest

-- The trivial character modulo `1` takes the value `1` everywhere.
theorem one_apply_zmod_one (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

-- Data at level `2` with trivial characters of conductor `1` and `t = 2`.
noncomputable def D (e : Bool) : EisData 2 (1 : DirichletCharacter ℂ 2) where
  u := 1
  v := 1
  t := 2
  ψ := 1
  φ := 1
  hu := one_dvd 2
  hv := one_dvd 2
  ht := dvd_refl 2
  mul_eq := by simp
  e2 := e

-- Without `e2`, the sequence is `n ↦ σ(n / 2)` on the multiples of `2`: it vanishes at `1`.
example (k : ℕ) : (D false).coeff k 1 = 0 := by
  simp [EisData.coeff, D]

-- With `e2`, the sequence is `n ↦ σ(n) - 2 σ(n / 2)`: at `1` it is `σ(1) = 1`.
example (k : ℕ) : (D true).coeff k 1 = 1 := by
  have he : (D true).e2 = true := rfl
  have ht : (D true).t = 2 := rfl
  have hψ : ∀ x, (D true).ψ x = 1 := one_apply_zmod_one
  have hφ : ∀ x, (D true).φ x = 1 := one_apply_zmod_one
  simp [EisData.coeff, EisensteinSeries.sigmaChar, he, ht, hψ, hφ]

-- In weight `2`, the eigenvalue at the good prime `3` is `ψ(3) + φ(3) · 3 = 4`.
example : (D false).eigenvalue 2 3 = 4 := by
  have hψ : ∀ x, (D false).ψ x = 1 := one_apply_zmod_one
  have hφ : ∀ x, (D false).φ x = 1 := one_apply_zmod_one
  simp only [EisData.eigenvalue, hψ, hφ]
  norm_num

end EisensteinBasisTest
