/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct

/-!
# Tests for the Gaussian norm products on `C₄ × C₄`
-/

namespace MetaMathlibExt.C4SqNormProductTest

private def sample (p : Fin 4 × Fin 4) : ℤ :=
  ![![1, 2, 0, 0], ![-1, 1, 0, 0], ![2, -1, 0, 0], ![1, 3, 0, 0]] p.1 p.2

-- The squared lengths of the four Gaussian factors are 34, 18, 2 and 34.
example : (c4SqBeta sample).norm = 34 * 18 ∧ (c4SqGamma sample).norm = 2 * 34 := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq sample
  exact ⟨hβ.trans (by rw [c4SqD_eq]; decide), hγ.trans (by rw [c4SqD_eq]; decide)⟩

private def vanishingGamma (p : Fin 4 × Fin 4) : ℤ :=
  if p = (0, 0) ∨ p = (1, 1) then 1 else 0

-- With α₀ = 1 and α₁ = i, one of the factors of γ vanishes.
example : (c4SqBeta vanishingGamma).norm = 4 ∧ (c4SqGamma vanishingGamma).norm = 0 := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq vanishingGamma
  rw [hβ, hγ, c4SqD_eq]
  decide

private def mixedSample (p : Fin 4 × Fin 4) : ℤ :=
  ![![3, -1, 1, 1], ![-1, 3, 0, 1], ![0, 4, -1, 0], ![3, 0, 0, 1]] p.1 p.2

-- Both subtracted squares are nonzero: the expressions are 18² - 4·8² and 62² - 4·21².
example : (c4SqBeta mixedSample).norm = 68 ∧ (c4SqGamma mixedSample).norm = 2080 := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub mixedSample
  exact ⟨hβ.trans (by rw [c4SqD_eq]; decide), hγ.trans (by rw [c4SqD_eq]; decide)⟩

private def vanishingBeta (p : Fin 4 × Fin 4) : ℤ :=
  if p = (0, 0) ∨ p = (1, 0) then 1 else 0

-- With α₀ = α₁ = 1 and α₂ = α₃ = 0, the β norm vanishes but the γ norm does not.
example : (c4SqBeta vanishingBeta).norm = 0 ∧ (c4SqGamma vanishingBeta).norm = 4 := by
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub vanishingBeta
  rw [hβ, hγ, c4SqD_eq]
  decide

private def coefficients (re im : Fin 4 → ℤ) (p : Fin 4 × Fin 4) : ℤ :=
  ![re p.1, im p.1, 0, 0] p.2

private def normProduct (a : Fin 4 × Fin 4 → ℤ) : ℤ :=
  (c4SqBeta a).norm * (c4SqGamma a).norm

private def crossProduct (e : Fin 8 → ℤ) : ℤ :=
  ((e 0 + e 2) * (e 5 + e 7) + (e 4 + e 6) * (e 1 + e 3)) *
    ((e 0 - e 2) * (e 1 - e 3) + (e 4 - e 6) * (e 5 - e 7))

-- Only α₃ = 1 + i is nonzero. The two norms are 4 and 4.
example :
    let a := coefficients ![0, 0, 0, 1] ![0, 0, 0, 1]
    let b := c4SqB a
    let c := c4SqC a
    b 0 + b 2 ≡ 0 [ZMOD 2] ∧ b 1 + b 3 ≡ 0 [ZMOD 2] ∧
      ¬ (b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]) ∧
      normProduct a = 16 := by
  dsimp only [normProduct]
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq (coefficients ![0, 0, 0, 1] ![0, 0, 0, 1])
  rw [hβ, hγ, c4SqD_eq]
  simp only [c4SqB_apply, c4SqC_apply]
  decide

-- Only α₃ = 2i is nonzero. The squared lengths of both β and γ are 16.
example :
    let a := coefficients ![0, 0, 0, 0] ![0, 0, 0, 2]
    let b := c4SqB a
    let c := c4SqC a
    b 0 + b 2 ≡ 0 [ZMOD 2] ∧ b 1 + b 3 ≡ 0 [ZMOD 2] ∧
      (b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]) ∧
      normProduct a = 256 := by
  dsimp only [normProduct]
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq (coefficients ![0, 0, 0, 0] ![0, 0, 0, 2])
  rw [hβ, hγ, c4SqD_eq]
  simp only [c4SqB_apply, c4SqC_apply]
  decide

-- Here β = 2 - 4i and γ = -4 + 4i, so the product is 20 · 32 = 128 · 5.
example :
    let a := coefficients ![0, 0, 0, 1] ![0, 0, 1, 2]
    c4SqB a 0 + c4SqB a 2 ≡ 1 [ZMOD 2] ∧ c4SqB a 1 + c4SqB a 3 ≡ 1 [ZMOD 2] ∧
      crossProduct (c4SqD a) ≡ 2 [ZMOD 4] ∧ normProduct a = 640 := by
  dsimp only [normProduct]
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq (coefficients ![0, 0, 0, 1] ![0, 0, 1, 2])
  rw [hβ, hγ, c4SqD_eq]
  simp only [c4SqB_apply]
  decide

-- With purely imaginary α, the two norms here are 64 and 4, with zero cross product.
example :
    let a := coefficients ![0, 0, 0, 0] ![0, 1, 1, 2]
    c4SqB a 0 + c4SqB a 2 ≡ 1 [ZMOD 2] ∧ c4SqB a 1 + c4SqB a 3 ≡ 1 [ZMOD 2] ∧
      crossProduct (c4SqD a) ≡ 0 [ZMOD 4] ∧ normProduct a = 256 := by
  dsimp only [normProduct]
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq (coefficients ![0, 0, 0, 0] ![0, 1, 1, 2])
  rw [hβ, hγ, c4SqD_eq]
  simp only [c4SqB_apply]
  decide

example :
    ∃ t : ℤ, normProduct (coefficients ![0, 0, 0, 1] ![0, 0, 1, 2]) = 2 ^ 7 * (2 * t + 1) := by
  refine ((c4Sq_norm_beta_gamma_two_power _).2 ?_ ?_).1 ?_
  · simp only [c4SqB_apply]; decide
  · simp only [c4SqB_apply]; decide
  · rw [c4SqD_eq]; decide

end MetaMathlibExt.C4SqNormProductTest
