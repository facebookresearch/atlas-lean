/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceMatrix
import Mathlib.Analysis.SpecificLimits.Basic
import Domains.Biology.PopulationGenetics.Coalescent.SFSCovariance

/-!
# Portfolio variance and diversification across uncorrelated assets

On a probability space, the variance of a weighted sum of `n ≥ 1` square-integrable returns is
`wᵀ Σ w`, with no restriction on the real weights. For a sequence of square-integrable returns
whose distinct pairs have zero covariance and whose variances are bounded above by a common
`σ²`, the variance of the equal-weight portfolio of its first `n ≥ 1` assets is the sum of their
variances divided by `n²`. It is at most `σ²/n` and tends to zero.

## References

* Sanjiv Ranjan Das, *Portfolio Optimization*, in *Data Science: Theories, Models, Algorithms,
  and Analytics* (2019), § “Diversification of a portfolio”, first three displayed equations.
  <https://srdas.github.io/MLBook2/31_PortfolioOptimization.html#Diversification-of-a-portfolio>
  The bound and limit here specialize the equal-weight formula to zero off-diagonal covariance
  and a uniform variance bound.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace MathlibExt.Economics.Finance.PortfolioReturn

open MathlibExt.Probability.Finance.PortfolioVariance
  (covMatrix portfolio_variance_eq_dotProduct_mulVec)
open MathlibExt.Biology.PopulationGenetics.Coalescent.SFSCovariance (variance_sum_eq_sum_covariance)

/-- **Portfolio variance and diversification across uncorrelated assets.** Under a probability
measure `μ`, for every `n ≥ 1` and every `L²(μ)` family `R : Fin n → Ω → ℝ`, the variance of
`∑ i, w i * R i` is `wᵀ Σ w`, where `Σ i j = cov[R i, R j; μ]` and the real weights `w` are
arbitrary. If a sequence `R : ℕ → Ω → ℝ` is square-integrable in each coordinate, has zero
covariance between every two distinct indices, and satisfies `Var[R i; μ] ≤ σ²` for all `i`
for some fixed real `σ`, then the variance `V n` of the equal-weight sum of its first `n` returns
is `(∑ i < n, Var[R i; μ]) / n² ≤ σ²/n` for `n ≥ 1`, and `V n → 0` as `n → ∞`.
The sequence starts at index zero; its `n = 0` term uses the empty sum (zero) and Lean's
`1 / 0 = 0` convention. Neither independence nor equality of the individual variances is required.

See Sanjiv Ranjan Das, *Portfolio Optimization*, § “Diversification of a portfolio”, first three
displayed equations. The uniform bound and limit are derived for the uncorrelated case. -/
theorem portfolio_variance_and_diversification {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    (∀ (n : ℕ), 0 < n → ∀ (R : Fin n → Ω → ℝ), (∀ i, MemLp (R i) 2 μ) → ∀ w : Fin n → ℝ,
      Var[fun ω => ∑ i, w i * R i ω; μ] = w ⬝ᵥ (covMatrix μ R *ᵥ w)) ∧
    (∀ (R : ℕ → Ω → ℝ) (σ : ℝ), (∀ i, MemLp (R i) 2 μ) →
      (∀ i j, i ≠ j → cov[R i, R j; μ] = 0) → (∀ i, Var[R i; μ] ≤ σ ^ 2) →
        let V : ℕ → ℝ := fun n => Var[fun ω => ∑ i ∈ range n, (1 / (n : ℝ)) * R i ω; μ]
        (∀ n, 0 < n → V n = (∑ i ∈ range n, Var[R i; μ]) / (n : ℝ) ^ 2 ∧ V n ≤ σ ^ 2 / n) ∧
          Tendsto V atTop (𝓝 0)) := by
  refine ⟨fun _ _ _ hR _ => portfolio_variance_eq_dotProduct_mulVec hR, ?_⟩
  intro R σ hR huncorr hσ V
  have hdiag (n : ℕ) : V n = (∑ i ∈ range n, Var[R i; μ]) / (n : ℝ) ^ 2 := by
    dsimp only [V]
    rw [variance_sum_eq_sum_covariance hR]
    calc
      _ = ∑ i ∈ range n, (1 / (n : ℝ)) ^ 2 * Var[R i; μ] := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_eq_single i]
        · rw [covariance_self (hR i).aemeasurable, pow_two]
        · intro j _ hji
          rw [huncorr i j hji.symm, mul_zero]
        · exact fun h => (h hi).elim
      _ = _ := by rw [← mul_sum, div_pow, one_pow, one_div, div_eq_inv_mul]
  have hbound (n : ℕ) (hn : 0 < n) : V n ≤ σ ^ 2 / n := by
    rw [hdiag]
    calc
      _ ≤ (∑ _i ∈ range n, σ ^ 2) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => hσ i) (sq_nonneg _)
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        field_simp
  refine ⟨fun n hn => ⟨hdiag n, hbound n hn⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (σ ^ 2)) ?_ ?_
  · exact Eventually.of_forall fun n => variance_nonneg _ _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using hbound n hn

end MathlibExt.Economics.Finance.PortfolioReturn
