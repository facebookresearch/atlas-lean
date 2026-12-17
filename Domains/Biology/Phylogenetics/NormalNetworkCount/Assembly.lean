/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.Bijection
public import Domains.Biology.Phylogenetics.NormalNetworkCount.EvalK1
public import Domains.Biology.Phylogenetics.NormalNetworkCount.EvalK2
import Mathlib.Algebra.BigOperators.Field
public import Domains.Biology.Phylogenetics.NormalNetworkCount.EvalK3

/-!
# The counts of normal networks with one, two and three reticulations

The exponential generating function of `vertexLabelledNormalCount k`, times `2^k k!`, is the
sum over acyclic placements of the products of block series (`egf_normal`). The evaluations
`Eval.K1.sum_mul_sqrtSeries`, `Eval.K2.sum_mul_sqrtSeries` and `Eval.K3.sum_mul_sqrtSeries`
identify it with the closed forms, whose odd coefficients `coeff_of_eq_one`,
`coeff_of_eq_two` and `coeff_of_eq_three` extract.

## Main results

* `egf_normal`;
* `normalCount_one`, `normalCount_two` and `normalCount_three`: the counts for $k = 1, 2, 3$.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open PowerSeries

open Classical in
-- The generating function of normal networks as a sum over placements.
theorem egf_normal (k : ℕ) (hk : 0 < k) :
    C ((2 ^ k * k.factorial : ℕ) : ℚ) *
        mk (fun n => (vertexLabelledNormalCount k n : ℚ) / n.factorial) =
      ∑ D ∈ Finset.univ.filter (fun D : NetMark k → Option (Fin k) => BlockAcyclic D),
        X ^ k * ∏ b : Option (Fin k), markedTreeEGF (forbidden D) (placedIn D b) := by
  simp_rw [← egf_placedBy]
  ext n
  simp only [coeff_C_mul, coeff_mk, map_sum]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_decorated_normal_eq_sum k n hk,
    ← card_decorated_normal k n]
  push_cast
  ring

private theorem egf_eq_of_mul {F G Y : PowerSeries ℚ} {c : ℕ} (hc : c ≠ 0) (S : PowerSeries ℚ)
    (h : C (c : ℚ) * F = G) (hG : G * S = C (c : ℚ) * Y) : F * S = Y := by
  have hC : (C (c : ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (C_injective)]
    exact_mod_cast hc
  apply mul_left_cancel₀ hC
  rw [← mul_assoc, h, hG]

-- `N₁,₂ₙ₊₁`.
theorem normalCount_one (n : ℕ) (hn : 1 ≤ n) :
    (vertexLabelledNormalCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * (n + 2) - 2 ^ n * (3 / 2)) := by
  have h := coeff_of_eq_one _ (egf_eq_of_mul (by norm_num) _ (egf_normal 1 (by norm_num))
    (by simpa using Eval.K1.sum_mul_sqrtSeries)) n hn
  rw [coeff_mk] at h
  rw [← h]
  field_simp

-- `N₂,₂ₙ₊₁`.
theorem normalCount_two (n : ℕ) (hn : 1 ≤ n) :
    (vertexLabelledNormalCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (3 * n - 7) * (n ^ 2 + 9 * n - 4)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n + 1) * (3 * n - 7))) := by
  have h := coeff_of_eq_two _ (egf_eq_of_mul (by norm_num) _ (egf_normal 2 (by norm_num))
    (by simpa using Eval.K2.sum_mul_sqrtSeries)) n hn
  rw [coeff_mk] at h
  rw [← h]
  field_simp

-- `N₃,₂ₙ₊₁`.
theorem normalCount_three (n : ℕ) (hn : 2 ≤ n) :
    (vertexLabelledNormalCount 3 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (n - 1) * (n ^ 4 + 15 * n ^ 3 - 158 * n ^ 2 + 324 * n + 40)) /
              (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 192) *
            (144 * n ^ 4 - 751 * n ^ 3 - 1089 * n ^ 2 + 9106 * n - 7080))) := by
  have h := coeff_of_eq_three _ (egf_eq_of_mul (by decide) _ (egf_normal 3 (by norm_num))
    (by simpa [Nat.factorial] using Eval.K3.sum_mul_sqrtSeries)) n hn
  rw [coeff_mk] at h
  rw [← h]
  field_simp

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
