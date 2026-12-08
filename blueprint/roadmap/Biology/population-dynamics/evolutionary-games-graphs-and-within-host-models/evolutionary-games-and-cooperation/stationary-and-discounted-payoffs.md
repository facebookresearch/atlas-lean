# Long-run and discounted payoffs in the two-state stochastic game

Let `b₁`, `b₂`, `c` be
real numbers, `q` a real vector on `Fin 6` and `p`, `p'` real vectors on `Fin 8`, all with entries
in `[0, 1]`, and let `M = transitionMatrix q p p'`, with the outcomes and the vectors indexed as
there. Then:

* `M` is row-stochastic;
* if every entry of `p` and of `p'` lies in the open interval `(0, 1)`, as for the strategies
  `withErrors ε p₀` and `withErrors ε p₀'` played with error rate `0 < ε < 1` by players with
  strategies `p₀`, `p₀'` with entries in `[0, 1]`
  (`Domains.Biology.Ecology.AlternatingDonationGame.withErrors_mem_Ioo`), and
  `q ≠ (1, 1, 1; 0, 0, 0)`, then `M` has exactly one stationary distribution `v`
  (`StochasticMatrix.IsStationary` for `stochasticMatrix hq hp hp'`), and for every real vector
  `v₀` with `∑ ω, v₀ ω = 1` the averages `n⁻¹ ∑_{t < n} payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and
  `n⁻¹ ∑_{t < n} cooperationRate (v₀ ᵥ* M ^ t)` tend to `payoff b₁ b₂ c v` and
  `cooperationRate v` as `n → ∞`;
* for `0 ≤ δ < 1` and every real vector `v₀`, the series `∑_{t ≥ 0} (1 - δ) v₀ (δ M)ᵗ` sums to
  `discountedVector δ v₀ q p p' = (1 - δ) v₀ (I₈ - δ M)⁻¹`, the series
  `∑_{t ≥ 0} (1 - δ) δᵗ payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and
  `∑_{t ≥ 0} (1 - δ) δᵗ cooperationRate (v₀ ᵥ* M ^ t)` sum to `payoff b₁ b₂ c` and
  `cooperationRate` of that vector, and if `v₀` is nonnegative with `∑ ω, v₀ ω = 1`, so is that
  vector.

When `v₀` is the distribution of the first round's outcome, `v₀ ᵥ* M ^ t` is the distribution of
the outcome of round `t`, so the limits are player 1's long-run payoff and the players' long-run
cooperation rate, and the sums are the normalized discounted payoff and cooperation rate with
continuation probability `δ`.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, "Calculation of payoffs in stochastic games", Equations 6–12, which state the uniqueness of the stationary distribution for strategies with errors and `q ≠ (1, 1, 1, 0, 0, 0)`, the payoff and cooperation-rate formulas and the discounted vector. The proofs are derived here: the existence from `MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary`, the uniqueness from an outcome reached from every outcome (`MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable`), the limits from `MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow`, the series from the Neumann series `MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one`, and the probability vector from `MathlibExt.Probability.AbelResolvent.vecMul_smul_inv_one_sub_smul_nonneg_and_sum_eq_one`.
