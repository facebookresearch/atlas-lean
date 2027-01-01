# The zero-lag kernel on a continuous modification

Let $E$ be a compact metric space with its Borel sets. Let $(K_u)_{u\ge 0}$ be Markov kernels on $E$ satisfying the Chapman–Kolmogorov equations $K_{u+v}=K_uK_v$ for $u,v\ge 0$. Assume the Feller property: for each $u\ge 0$ and real continuous $g$ on $E$, the function

$$
(K_u g)(z)=\int_E g(y)\,K_u(z,dy)
$$

is continuous in $z$.

Fix $x\in E$. On $E^{[0,\infty)}$ with the product $\sigma$-field and the [path measure](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md) $P_x$, let $X$ have continuous paths. For each fixed $u\ge 0$, assume $X_u$ is measurable and $X_u(\omega)=\omega(u)$ for $P_x$-almost every $\omega$. Write $\mathcal F^X_s=\sigma(X_u:0\le u\le s)$.

**Theorem.** For each $0\le s\le t$ and real $g\in C(E)$,

$$
\mathbb E_{P_x}[g(X_t)\mid\mathcal F^X_s]=(K_{t-s}g)(X_s)
\qquad P_x\text{-almost surely}.
$$

In particular, $(K_0g)(X_s)=g(X_s)$ almost surely for each fixed $s$ and $g$. This is an identity at the random state, not an assertion that $K_0$ is the identity kernel on $E$. Even for $s=0$ the state has law $K_0(x,\cdot)$ and need not equal $x$.

## Depends on

- [Path-space measure of a Markov semigroup](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)
- [Natural filtration of a process](../../../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Positive-lag conditional identity in the natural filtration](positive-lag-conditional-identity-in-the-natural-filtration.md)
- [Integrals of conditional expectations over events in the conditioning σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness of the conditional expectation](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Related results

- [Markov property of the neutral Wright–Fisher realization](../../neutral-wright-fisher-martingale-problem/cond-exp-modified-process-eq-wf-semigrou.md)

## Expansion

Establish the equal-time identity without assuming convergence of $K_hg$ to $g$ at every state as $h$ decreases to zero.

## Sources

The equal-time case is derived here.
