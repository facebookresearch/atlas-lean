# Markov property of the continuous canonical process of a Chapman-Kolmogorov family

Let $E$ be a compact metric space with its Borel sets. For $u\ge 0$ let $K_u$ be Markov kernels satisfying $K_{u+v}=K_uK_v$ for $u,v\ge 0$. Suppose they have the Feller property: for each real continuous $g$ on $E$, the function

$$
(K_u g)(z)=\int_E g(y)\,K_u(z,dy)
$$

is continuous on $E$.

Fix $x\in E$ and let $P_x$ be the path measure of these kernels with starting parameter $x$. Its time-zero marginal is $K_0(x,\cdot)$, which need not be a point mass at $x$. Equip the path space $E^{[0,\infty)}$ with the product $\sigma$-field. Let $X$ be a continuous modification of the coordinate process. For each $u\ge 0$, require $X_u$ to be measurable from this path space to $E$ with its Borel $\sigma$-field. The paths of $X$ are continuous and, for each fixed $u\ge 0$, $X_u(\omega)=\omega(u)$ for $P_x$-almost every $\omega$. Use the natural filtration $\mathcal F^X_s=\sigma(X_u:0\le u\le s)$ of the modification.

For $0\le s\le t$ and every real $g\in C(E)$,

$$
\mathbb E_{P_x}[g(X_t)\mid\mathcal F^X_s]=(K_{t-s}g)(X_s)\qquad P_x\text{-almost surely}.
$$

## Depends on

- [Path-space measure of a Markov semigroup](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)
- [Natural filtration of a process](../../../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Ordered finite projections of the Markov path measure](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-ordered-path-measure.md)
- [Finite-dimensional laws of modifications](finite-dimensional-laws-of-modifications.md)
- [Conditional probabilities from finite chain laws](conditional-probabilities-from-finite-chain-laws.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness of the conditional expectation](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Related results

- [Markov property of the neutral Wright–Fisher realization](../../neutral-wright-fisher-martingale-problem/cond-exp-modified-process-eq-wf-semigrou.md)

## Expansion

1. For each finite list of strictly increasing nonnegative times, the joint law of the corresponding values of $X$ is the finite chain law with starting parameter $x$.
2. For $0\le s<t$ and every bounded Borel function $g:E\to\mathbb R$, the conditional expectation of $g(X_t)$ given $\mathcal F^X_s$ equals $(K_{t-s}g)(X_s)$ almost surely under $P_x$.
3. For each $s\ge 0$ and every real $g\in C(E)$, $(K_0g)(X_s)=g(X_s)$ almost surely under $P_x$.

## Sources

- C. R. Shalizi with A. Kontorovich, [*Almost None of the Theory of Stochastic Processes*](https://stat.cmu.edu/~cshalizi/almost-none/v0.1.1/almost-none.pdf), version 0.1.1, 3 July 2010, Theorem 106, (8.7)–(8.12), pp. 63–64, for the finite laws at strictly increasing times; Theorem 133, (9.12), p. 75, for the bounded test function identity at positive lags. The equal-time case $s=t$ is derived here.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), DOI 10.1002/9780470316658, Chapter 4, Section 1 (not read; unverified).
