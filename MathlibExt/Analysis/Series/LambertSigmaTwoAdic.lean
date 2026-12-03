/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LambertSeries
import MathlibExt.Analysis.Series.LambertTwoAdicMultisection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-adic expansion of the weighted Lambert series

The exponent-one case of the power-weighted Lambert multisection, expressed using
`lambertF` and `lambertG`.
-/

namespace MetaMathlibExt

private theorem lambertFMu_one (z : {q : ℂ // ‖q‖ < 1}) :
    lambertFMu z ⟨1, le_rfl⟩ = lambertF z := by
  unfold lambertFMu lambertF
  exact tsum_congr fun _ => by simp only [lambertFMuSummand, lambertFSummand, pow_one]

private theorem lambertGMu_one (z : {q : ℂ // ‖q‖ < 1}) :
    lambertGMu z ⟨1, le_rfl⟩ = lambertG z := by
  unfold lambertGMu lambertG
  exact tsum_congr fun _ => by simp only [lambertGMuSummand, lambertGSummand, pow_one]

/-- **$2$-adic expansion of the weighted Lambert series $f$.** For every complex number $q$ with
$|q| < 1$, the weighted Lambert series $f(q) = \sum_{n \ge 1} n q^n / (1 - q^n)$ and
$g(q) = \sum_{n \ge 1} n q^n / (1 + q^n)$ satisfy
$f(q) = \sum_{j, k \ge 0} 2^{2j+k} \bigl(g(q^{2^{j+k}}) - 4 g(q^{2^{j+k+1}})\bigr)$.
Here the weight is exactly $n$, the exponent-one case of the more general power weight.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Corollary 16 (`jis-2024-24.5.5-cor-16`). -/
public theorem lambert_sigma_eq_tsum_twoAdic (q : ℂ) (hq : ‖q‖ < 1) :
    lambertF ⟨q, hq⟩
      = ∑' x : ℕ × ℕ, (2 : ℂ) ^ (2 * x.1 + x.2)
          * (lambertG ⟨q ^ 2 ^ (x.1 + x.2),
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))⟩
            - 4 * lambertG ⟨q ^ 2 ^ (x.1 + x.2 + 1),
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))⟩) := by
  have h4 : (2 : ℂ) ^ (2 : ℕ) = 4 := by norm_num
  simpa only [lambertFMu_one, lambertGMu_one, Nat.reduceAdd, h4] using
    lambertMu_sigma_eq_tsum_twoAdic ⟨1, le_rfl⟩ q hq

end MetaMathlibExt
