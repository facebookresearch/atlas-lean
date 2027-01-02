# Positive-lag conditional identity in the natural filtration

Let $E$ be a compact metric space with its Borel sets, $x\in E$, and $(K_u)_{u\ge 0}$ Markov kernels on $E$ satisfying $K_{u+v}=K_u K_v$ for $u,v\ge 0$. Use their [path measure](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md) $P_x$ on $E^{[0,\infty)}$ with the product $\sigma$-field. For each $u\ge 0$, let $X_u$ be measurable and equal to $\omega\mapsto\omega(u)$ almost surely under $P_x$. Let $\mathcal F^X_s=\sigma(X_u:0\le u\le s)$ be the natural filtration of $X$.

**Lemma.** For each $0\le s < t$ and bounded Borel function $g:E\to\mathbb R$,

$$
\mathbb E_{P_x}[g(X_t)\mid\mathcal F^X_s]
= (K_{t-s}g)(X_s)
= \int_E g(y)\,K_{t-s}(X_s,dy)
\qquad P_x\text{-almost surely}.
$$

This includes $s=0$ with $X_0$ of law $K_0(x,\cdot)$. Neither path continuity nor the Feller property is assumed.

## Depends on

- [Path-space measure of a Markov semigroup](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)
- [Natural filtration of a process](../../../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Finite laws after a measurable path modification](finite-laws-after-a-measurable-path-modification.md)
- [Conditional probabilities from finite chain laws](conditional-probabilities-from-finite-chain-laws.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness of the conditional expectation](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Expansion

Pass from conditional probabilities to bounded real tests. On a past cylinder, several observations at the same time refer to a single coordinate, not to successive transitions of duration zero.

## Sources

- C. R. Shalizi with A. Kontorovich, [*Almost None of the Theory of Stochastic Processes*](https://stat.cmu.edu/~cshalizi/almost-none/v0.1.1/almost-none.pdf), version 0.1.1, 3 July 2010, Theorem 133, (9.12), p. 75, for the bounded test function identity at positive lags (not read; unverified).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), DOI 10.1002/9780470316658, Chapter 4, Section 1 (not read; unverified).
