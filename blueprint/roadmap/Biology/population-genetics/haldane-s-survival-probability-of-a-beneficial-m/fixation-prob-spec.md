# Fixation probability of a mutant under time-varying birth and death rates

**Fixation probability of a mutant under time-varying birth and death rates** (Marrec and
Bitbol 2020, Eqs. (4) and (5) and Supporting Information, section 1; the extinction probability of
a linear birth–death process with time-varying rates is due to Kendall 1948). In the model `M`:

1. Let a single mutant appear at time `t₀ ≥ 0`, and let `P t i`, the probability of `i` mutants at
   time `t`, solve with values in `[0, 1]` the master equation of the linear birth–death process
   with birth rate `f_M(t) (1 - N_W(t)/K)` and death rate `g_M` started from one mutant at time
   `t₀` (`IsForwardSolution`). Then the probability that the mutant lineage never dies out,
   `p_fix(t₀) = 1 - lim_{t → ∞} P t 0`, is
   `1 / (1 + g_M ∫_{t₀}^∞ e^{ρ(t)} dt)` with `ρ(t) = ∫_{t₀}^t [g_M - f_M(u) (1 - N_W(u)/K)] du`
   (`fixationProb M t₀`, which is `0` when `g_M > 0` and the integral diverges).
2. In a deteriorating environment, where `f_W(t) → 0` while `g_W > 0`, so that the wild type is
   present at every time (`NW_pos`) but vanishes (`tendsto_NW_atTop`), the fixation probability of
   a mutant of constant fitness `f_M = c`, with `0 < c` and `g_M ≤ c`, tends to `1 - g_M / c` as
   `t₀ → ∞`.
