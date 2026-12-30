# Finite-dimensional convergence of rescaled neutral Wright–Fisher chains

Let $P_t$ be [the neutral Wright–Fisher diffusion semigroup](wf-semigroup.md), and suppose that the rescaled one-generation operators converge uniformly, $(\text{one Wright–Fisher generation on } M \text{ copies})^{\lfloor tM \rfloor} f \to P_t f$ for $f \in C[0, 1]$, as in [the diffusion approximation of the transition operators](tendsto-wf-step-pow-floor.md). Let $X^{(M)}$ be the neutral Wright–Fisher frequency chain on $M$ gene copies started at $x_M \to x$, and $0 \le t_1 < \cdots < t_k$. Then the laws of

$$\bigl(X^{(M)}_{\lfloor t_1 M \rfloor}, \dots, X^{(M)}_{\lfloor t_k M \rfloor}\bigr)$$

converge weakly to the finite-dimensional distribution of the neutral Wright–Fisher diffusion started at $x$ at times $t_1, \dots, t_k$.

## Depends on

- [Neutral Wright–Fisher diffusion semigroup](wf-semigroup.md)
- [Diffusion approximation of the Wright–Fisher transition operators](tendsto-wf-step-pow-floor.md)
- [One generation of the neutral Wright–Fisher chain](wf-step.md), for the operator $W_M$ on $C[0, 1]$.
- [Finite-state Markov chain with a given transition matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Neutral Wright–Fisher transition matrix](../../../wright-fisher-markov-chain/wright-fisher.md)
- [Allele frequency of a Wright–Fisher state](../../../wright-fisher-markov-chain/coe-z.md)
- [Path-space measure of a Markov semigroup](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)
- [Canonical path measure of the raw Wright–Fisher process](../construction-of-the-neutral-wright-fisher-diffus/raw-measure.md)
- [Continuous realization as a process with values in the unit interval](../neutral-wright-fisher-martingale-problem/modified-state.md)

## Proof depends on

- [Finite Markov chains satisfy the general Markov property](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Chapman–Kolmogorov equations for bounded measurable functions](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/cond-exp-comp-eq-integral-pow.md), for conditional expectations over any number of generations.
- [Wright–Fisher step is the Bernstein operator](wf-step-apply.md)
- [Iterated Wright–Fisher generations are sup-norm contractions](norm-wf-step-pow-le.md)
- [Expectations of the realization are given by the semigroup](../neutral-wright-fisher-martingale-problem/integral-modified-state.md)
- [Markov property of the neutral Wright–Fisher realization](../neutral-wright-fisher-martingale-problem/cond-exp-modified-process-eq-wf-semigrou.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Expansion

1. **Uniform convergence over observation gaps.** For fixed $0 \le s \le t$ and $f_M, f \in C[0, 1]$ with $\|f_M-f\|_\infty \to 0$,

    $$\bigl\|W_M^{\lfloor tM \rfloor - \lfloor sM \rfloor} f_M - P_{t-s} f\bigr\|_\infty \to 0.$$

2. **Convergence of product expectations.** For $f_1, \dots, f_k \in C[0, 1]$ and the neutral Wright–Fisher diffusion $Y$ started at $x$,

    $$\mathbb E\!\left[\prod_{i=1}^k f_i\bigl(X^{(M)}_{\lfloor t_i M \rfloor}\bigr)\right] \to \mathbb E\!\left[\prod_{i=1}^k f_i(Y_{t_i})\right].$$

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 1, Section 6, Chapter 4, Section 2, and Chapter 10, Theorem 1.1.
