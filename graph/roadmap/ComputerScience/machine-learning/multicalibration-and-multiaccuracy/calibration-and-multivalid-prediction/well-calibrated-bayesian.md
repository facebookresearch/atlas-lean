# Dawid's theorem: a coherent Bayesian expects to be well calibrated

A coherent forecaster who issues the conditional probability of each binary event under her own joint distribution is, by her own probability, almost surely calibrated along every fixed predictable selection rule that picks infinitely many occasions.

Let $Y_1, Y_2, \dots \in \{0,1\}$ have joint law $P$ (the forecaster's), $\mathcal{F}_{t}$ the past up to time $t$, and $p_t = P(Y_t = 1 \mid \mathcal{F}_{t-1})$ the forecasts. A selection rule is a sequence $S_t \in \{0,1\}$ with $S_t$ $\mathcal{F}_{t-1}$-measurable (it may depend on past outcomes and on $p_t$); write $N_T = \sum_{t \le T}S_t$.

**Theorem (Dawid).** For each fixed selection rule, $P$-almost surely on the event $\{N_T \to \infty\}$,

$$
\frac{1}{N_T}\sum_{t \le T}S_t(Y_t - p_t) \to 0 .
$$

Hence, for any fixed countable family of selection rules, the forecaster is $P$-almost surely calibrated along all of them simultaneously; in particular selecting the times with $p_t$ in a fixed interval shows that the empirical frequency matches the average forecast there. The conclusion cannot hold simultaneously for all selections: on each sample path some deterministic subset contains only the times with $Y_t = 1$.

## Expansion

The sums $M_T = \sum_{t \le T}S_t(Y_t - p_t)$ form a martingale with bounded increments and predictable quadratic variation at most $N_T$; the martingale convergence theorem for $\sum S_t(Y_t - p_t)/N_t$ together with Kronecker's lemma gives $M_T/N_T \to 0$ almost surely on $\{N_T \to \infty\}$. A good expansion adds pages for the martingale strong law via predictable quadratic variation and Kronecker's lemma.

## Depends on

None.

## Proof depends on

- [Almost-sure convergence of a martingale series](../../../../Probability/martingales/martingale-convergence-theorems/ae-exists-tendsto-sum-div-succ.md)
- [Square-integrable martingale convergence](../../../../Probability/martingales/martingale-convergence-theorems/ae-tendsto-of-tendsto-predictable-quad-v.md)

## Sources

- A. P. Dawid, *The well-calibrated Bayesian*, Journal of the American Statistical Association 77(379) (1982), main theorem (Section 3) on calibration of coherent Bayesian forecasts. <https://doi.org/10.1080/01621459.1982.10477856>
