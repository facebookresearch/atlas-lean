# Information ratio bound for linear bandits

In the Bayesian regret setting with reward range of width at most one, let $\mathcal A$ be a finite nonempty set of vectors in $\mathbb R^d$. Suppose that for every law $p\in\mathcal P$ there is a vector $\theta_p\in\mathbb R^d$ such that, with $p_a$ the marginal of $p$ at action $a$,

$$
\int R(y)\,p_a(dy)=a^{\mathsf T}\theta_p\qquad\text{for every }a\in\mathcal A.
$$

For Thompson sampling, let $\Delta_t$ and $g_t$ be the expected one-round regret and information gain about the optimal action under the posterior before round $t$. Then for each $t\ge 1$, almost surely

$$
\Delta_t^2\le \frac d2\,g_t,
$$

that is, the information ratio is at most $d/2$.

## Expansion

- Prove the trace bound $\operatorname{tr}(M)\le\sqrt{\operatorname{rank}(M)}\,\|M\|_F$ for every real square matrix $M$, without assuming symmetry, where $\|M\|_F$ is the Frobenius norm (Fact 10, Appendix A.2).
- Give the rank bound for the matrix of posterior mean differences weighted by the square roots of the optimal-action probabilities.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Information ratio of Thompson sampling](thompson-sampling-information-ratio.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Posterior identities for Thompson sampling regret and information gain](thompson-sampling-posterior-identities.md)
- [Pinsker's inequality for probability measures](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../../Probability/convergence-of-measures/integral-sub-integral-le-two-mul-total-v.md): applied to a centred and rescaled reward in the bounded-mean comparison.
- [Rank of a product of matrices](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md)
- [Squared Frobenius norm as the sum of squared singular values](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/sum-sq-singular-values-eq-sum-sq-norm-of.md): the norm identity in (8), not the trace bound.

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §6.1, Proposition 2, pp. 14-15; §6.2, Facts 9-10, pp. 15-16 and Appendix A, pp. 20-21; §6.5, Proposition 5 and proof, pp. 18-19.
