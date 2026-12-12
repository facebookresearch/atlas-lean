/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.GeometricProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of the even-grade contraction sign, repeated exterior factors, and a degenerate form. -/

noncomputable section
open CliffordAlgebra

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num : (2 : ℚ) ≠ 0)

private abbrev V := Fin 2 → ℚ
private abbrev Q := QuadraticMap.weightedSumSquares ℚ (1 : Fin 2 → ℚ)
private abbrev e (i : Fin 2) : V := Pi.single i 1
private abbrev g (i : Fin 2) := ι Q (e i)
private abbrev biv := g 0 * g 1
private abbrev Φ := equivExterior Q
private abbrev P (k : ℕ) (x : CliffordAlgebra Q) :=
  Φ.symm (GradedAlgebra.proj (fun j => ⋀[ℚ]^j V) k (Φ x))

-- Left multiplication by e₀ contracts e₀e₁ to e₁. The outer component is zero. Checking
-- both components distinguishes the two signs in the even-grade formulas.
example : P 1 (g 0 * biv) = g 1 ∧ P 3 (g 0 * biv) = 0 := by
  have ho : Q.IsOrtho (e 0) (e 1) := by
    change Q (e 0 + e 1) = Q (e 0) + Q (e 1)
    norm_num [Q, e, Fin.sum_univ_two, Pi.single_apply]
  have hz : Q.associated (e 0) (e 1) = 0 := QuadraticMap.associated_isOrtho.mpr ho
  have hsq : g 0 * g 0 = 1 := by
    rw [ι_sq_scalar]; norm_num [Q, e, Fin.sum_univ_two, Pi.single_apply]
  have hl : g 0 * biv = g 1 := by rw [biv, ← mul_assoc, hsq, one_mul]
  have hr : biv * g 0 = -g 1 := by
    rw [biv, mul_assoc, ι_mul_ι_comm_of_isOrtho ho.symm, mul_neg, ← mul_assoc, hsq, one_mul]
  have hΦ : Φ biv = ExteriorAlgebra.ι ℚ (e 0) * ExteriorAlgebra.ι ℚ (e 1) := by
    simp only [Φ, biv, g, equivExterior, changeFormEquiv_apply, changeForm_ι_mul_ι, map_neg,
      LinearMap.neg_apply, hz, neg_zero, map_zero, sub_zero]
  have h₁ (v : V) : ExteriorAlgebra.ι ℚ v ∈ ⋀[ℚ]^1 V := by
    change _ ∈ (ExteriorAlgebra.ι ℚ).range ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hb : Φ biv ∈ ⋀[ℚ]^2 V := by
    rw [hΦ]; exact SetLike.mul_mem_graded (h₁ (e 0)) (h₁ (e 1))
  obtain ⟨-, pl, pu, dl, du, -, -⟩ := GeometricProduct.inner_outer_decomposition Q |>.2.2.2
    2 (e 0) biv hb
  refine ⟨pl.trans (dl.trans ?_), pu.trans (du.trans ?_)⟩
  · change (2 : ℚ)⁻¹ • (g 0 * biv - (-1 : ℚ) ^ 2 • (biv * g 0)) = g 1
    rw [hl, hr]; norm_num [sub_neg_eq_add, ← two_smul ℚ, smul_smul]
  · change (2 : ℚ)⁻¹ • (g 0 * biv + (-1 : ℚ) ^ 2 • (biv * g 0)) = 0
    rw [hl, hr]; norm_num

-- In characteristic three the two distinct basis vectors for the zero quadratic form
-- anticommute but do not commute. In particular their exterior product need not vanish.
example : let K := ZMod 3
          let Q₀ : QuadraticForm K (Fin 2 → K) := 0
          let X := ι Q₀ (Pi.single 0 1)
          let Y := ι Q₀ (Pi.single 1 1)
          X * Y = -(Y * X) ∧ X * Y ≠ Y * X := by
  intro K Q₀ X Y
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide : (2 : ZMod 3) ≠ 0)
  obtain ⟨-, -, -, -, hcomm, -, hanti⟩ := GeometricProduct.inner_outer_decomposition Q₀ |>.2.2.1
    (Pi.single 0 1) (Pi.single 1 1)
  refine ⟨hanti.mpr (by simp [Q₀, QuadraticMap.isOrtho_def]), fun h => (hcomm.mp h) ?_⟩
  have he : (![Pi.single 0 (1 : K), Pi.single 1 1] : Fin 2 → Fin 2 → K) =
      Pi.basisFun K (Fin 2) := by
    funext i; rw [Pi.basisFun_apply]; fin_cases i <;> rfl
  rw [he]; exact (Pi.basisFun K (Fin 2)).linearIndependent
