# Information ratio bound for a finite action set

Let $K=|\mathcal A|\ge 1$ in the Bayesian regret setting with reward range of width at most one. For Thompson sampling, let $\Delta_t$ be the expected regret in round $t$ and $g_t$ the information gain about the optimal action, both under the posterior before that round. For each $t\ge 1$, almost surely

$$
\Delta_t^2\le \frac{K}{2}\,g_t.
$$

No independence between the outcomes of different actions in the same round is required for this bound $\Gamma_t\le K/2$.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Information ratio of Thompson sampling](thompson-sampling-information-ratio.md)

## Proof depends on

- [Posterior identities for Thompson sampling regret and information gain](thompson-sampling-posterior-identities.md)
- [Pinsker's inequality for probability measures](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../../Probability/convergence-of-measures/integral-sub-integral-le-two-mul-total-v.md): applied to a centred and rescaled reward in the bounded-mean comparison.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §2, pp. 6-7; §6.1, Proposition 2, pp. 14-15; §6.2, Fact 9, p. 15 and Appendix A.1, pp. 20-21; §6.3, Proposition 3 and proof, p. 16.
