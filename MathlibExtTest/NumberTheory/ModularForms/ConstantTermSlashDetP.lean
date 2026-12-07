/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ConstantTermSlashDetP

open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups

#check @heckeUpperMatrix_mul_mapGL_eq_of_not_dvd
#check @heckeUpperMatrix_mul_mapGL_eq_of_dvd
#check @heckeDiagMatrix_mul_mapGL_eq_of_not_dvd
#check @heckeDiagMatrix_mul_mapGL_eq_of_dvd
#check @card_not_dvd_add_mul

-- For `σ = 1` and `p = 3`, all three upper cosets are generic (`3 ∣ σ₁₀ = 0`).
example : ((Finset.range 3).filter fun j : ℕ =>
    ¬ ((3 : ℕ) : ℤ) ∣ (1 : SL(2, ℤ)) 0 0 + j * (1 : SL(2, ℤ)) 1 0).card = 3 := by
  rw [card_not_dvd_add_mul Nat.prime_three (1 : SL(2, ℤ))]
  simp

-- For `σ = S = !![0, -1; 1, 0]` and `p = 5`, exactly one of the five upper cosets is special.
example : ((Finset.range 5).filter fun j : ℕ =>
    ¬ ((5 : ℕ) : ℤ) ∣ ModularGroup.S 0 0 + j * ModularGroup.S 1 0).card = 4 := by
  simpa [ModularGroup.S] using card_not_dvd_add_mul Nat.prime_five ModularGroup.S

-- `diag(p, 1) · 1 = 1 · diag(p, 1)`: the special diagonal case at `σ = 1`.
example (p : ℕ) (hp : p.Prime) :
    ∃ (γ : SL(2, ℤ)) (β : GL (Fin 2) ℝ),
      (β : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] ∧
      heckeDiagMatrix p * mapGL ℝ (1 : SL(2, ℤ)) = mapGL ℝ γ * β ∧
      p * γ 1 0 = (1 : SL(2, ℤ)) 1 0 ∧ γ 1 1 = (1 : SL(2, ℤ)) 1 1 :=
  heckeDiagMatrix_mul_mapGL_eq_of_dvd hp 1 (by simp)
