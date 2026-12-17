/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel

/-!
# Sign of the limiting cherry–pitchfork covariance under Ford's alpha model

The limiting covariance `ρ` of `(Aₙ, Cₙ) / √n` is negative for `0 ≤ α < 1 / 2`, zero at
`α = 1 / 2`, and positive for `1 / 2 < α < 1`; the limiting covariance matrix `S` is zero at
`α = 1`. The sign follows from the closed form of `fordRho`: the prefactor
`(1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α))` is positive on `[0, 1)`, while the second factor
`(-(2 - α) * (1 - 2 * α) / 2)` has the sign of `2 * α - 1` and vanishes at `α = 1 / 2`.
At `α = 1` every entry of `fordCov` has a factor `1 - α = 0`.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, [*Distributions of cherries and pitchforks for the
  Ford model*](https://doi.org/10.1016/j.tpb.2022.12.002), Theoretical Population Biology 149
  (2023), 27–38; numbering as in arXiv:2110.02850.
-/

namespace Domains.Biology.FordAlphaCherryPitchforkFordAlphaCovSign

open Domains.Biology.Phylogenetics.FordAlphaModel

private theorem prefactor_pos (a : ℝ) (ha1 : a < 1) :
    0 < (1 - a) / ((3 - 2 * a) ^ 2 * (5 - 4 * a)) := by
  have h1 : 0 < 1 - a := by linarith
  have h32 : 0 < 3 - 2 * a := by linarith
  have hsq : 0 < (3 - 2 * a) ^ 2 := sq_pos_of_ne_zero (ne_of_gt h32)
  have h54 : 0 < 5 - 4 * a := by linarith
  have hden : 0 < (3 - 2 * a) ^ 2 * (5 - 4 * a) := mul_pos hsq h54
  exact div_pos h1 hden

private theorem second_factor_neg (a : ℝ) (ha : a < 1 / 2) :
    -(2 - a) * (1 - 2 * a) / 2 < 0 := by
  have h12a : 0 < 1 - 2 * a := by linarith
  have hneg : -(2 - a) < 0 := by linarith
  have hprod : -(2 - a) * (1 - 2 * a) < 0 := mul_neg_of_neg_of_pos hneg h12a
  exact div_neg_of_neg_of_pos hprod (by norm_num)

private theorem second_factor_pos (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    0 < -(2 - a) * (1 - 2 * a) / 2 := by
  have h12a : 1 - 2 * a < 0 := by linarith
  have hneg : -(2 - a) < 0 := by linarith
  have hprod : 0 < -(2 - a) * (1 - 2 * a) := mul_pos_of_neg_of_neg hneg h12a
  exact div_pos hprod (by norm_num)

/-- **Sign of the limiting cherry–pitchfork covariance under Ford's alpha model.** The
limiting covariance `ρ` of `(Aₙ, Cₙ) / √n` is negative for `0 ≤ α < 1 / 2`, zero at
`α = 1 / 2`, positive for
`1 / 2 < α < 1`, and the limiting covariance matrix `S` is zero at `α = 1`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (v), and Remark 3, item 3, for `S = 0` at `α = 1`. -/
public theorem ford_alpha_cov_sign :
    ((∀ a : ℝ, 0 ≤ a → a < 1 / 2 → fordRho a < 0) ∧ fordRho (1 / 2) = 0 ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 → 0 < fordRho a) ∧ fordCov 1 = 0)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ ha
    unfold fordRho
    exact mul_neg_of_pos_of_neg (prefactor_pos a (by linarith))
      (second_factor_neg a ha)
  · unfold fordRho
    norm_num
  · intro a ha ha1
    unfold fordRho
    exact mul_pos (prefactor_pos a ha1) (second_factor_pos a ha ha1)
  · unfold fordCov fordTauSq fordRho fordSigSq
    norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

end Domains.Biology.FordAlphaCherryPitchforkFordAlphaCovSign
