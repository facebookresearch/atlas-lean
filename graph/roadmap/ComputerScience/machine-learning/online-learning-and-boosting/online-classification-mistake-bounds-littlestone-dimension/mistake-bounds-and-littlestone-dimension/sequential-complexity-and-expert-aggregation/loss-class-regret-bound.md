# Sequential complexity of the loss class bounds minimax regret

Consider the general game for an integer $T\ge 1$, with nonempty move spaces $A$ for the learner and $Z$ for the adversary, a nonempty comparator set $\mathcal F\subseteq A$ and loss $\ell:A\times Z\to\mathbb R$. Suppose $A$ lies in a separable metric space and give it its Borel σ-algebra; fix a σ-algebra on $Z$ and give $Z^T$ the product σ-algebra. Write $\Delta(S)$ for the probability measures on $S$, and suppose $\Delta(A)$ is compact for weak convergence of probability measures.

Assume the minimax interchange applies in every round at every history: for the continuation term $\xi(z)$, the order $\inf_q\sup_p$ can be reversed to $\sup_p\inf_q$ in

$$
\inf_{q\in\Delta(A)}\sup_{p\in\Delta(Z)}
\mathbb E_{a\sim q,\,z\sim p}[\ell(a,z)+\xi(z)],
$$

where the draws are independent and $\xi$ is the remaining game value after removing the learner's losses through this round. Assume the expectations and conditional laws in these expressions and the bound below are well defined.

Put $\ell(\mathcal F)=\{z\mapsto\ell(f,z):f\in\mathcal F\}$. Then

$$
\frac{V_T(\mathcal F,Z)}{T}
\le \sup_P\mathbb E_P\left[\sup_{g\in\ell(\mathcal F)}\frac1T\sum_{t=1}^T
\left(\mathbb E_P[g(Z_t)\mid Z_1,\ldots,Z_{t-1}]-g(Z_t)\right)\right]
\le 2\mathfrak R_T(\ell(\mathcal F)).
$$

Here $P$ ranges over all joint laws of $(Z_1,\ldots,Z_T)$ on $Z^T$. Each inner mean uses the conditional law of the next move given the past, or the marginal law at $t=1$.

## Expansion

The cited proof of Theorem 7 uses two results that have no page yet. Give each a planned page and link both under `## Proof depends on`:

- the dual expression for the value of the repeated game, under the minimax interchange assumed above (Theorem 1, p. 157);
- sequential symmetrization: the expected supremum of the averaged martingale differences is at most twice the sequential Rademacher complexity (§3, equation (3), p. 159).

## Depends on

- [Minimax value of online prediction](minimax-value-of-online-prediction.md)
- [Sequential Rademacher complexity](sequential-rademacher-complexity.md)
- [Separable space](../../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution (kernel form)](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §2, Theorem 1, p. 157 and improper play, p. 158; §3, equation (3), p. 159; §5, Theorem 7, p. 162; Appendix A, equation (17), p. 172; Appendix B, equation (23) and the extension to improper play, p. 175.
