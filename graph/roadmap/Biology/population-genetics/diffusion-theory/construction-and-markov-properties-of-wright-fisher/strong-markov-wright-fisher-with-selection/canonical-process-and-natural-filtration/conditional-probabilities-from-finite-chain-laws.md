# Conditional probabilities from finite chain laws

Let $E$ be a compact metric space with its Borel sets, $x\in E$, and $(K_u)_{u\ge 0}$ Markov kernels on $E$ satisfying $K_{u+v}=K_uK_v$ for $u,v\ge 0$. Let $X$ be an $E$-valued process on a probability space $(\Omega,\mathcal A,P)$. Suppose that for every ordered list $0\le r_1<\cdots<r_m$, $m\ge 1$, the law of $(X_{r_1},\ldots,X_{r_m})$ is the finite chain law with starting parameter $x$: the first state has law $K_{r_1}(x,\cdot)$ and each subsequent transition uses $K_{r_j-r_{j-1}}$ for $2\le j\le m$. In particular, $X_0$ has law $K_0(x,\cdot)$, not necessarily $\delta_x$.

Write $\mathcal F^X_s=\sigma(X_u:0\le u\le s)$ for the natural filtration. For $0\le s<t$ and each Borel set $C\subseteq E$,

$$
P(X_t\in C\mid\mathcal F^X_s)=K_{t-s}(X_s,C)\qquad P\text{-almost surely}.
$$

The conditional probability is the conditional expectation of the indicator of $\{X_t\in C\}$.

## Depends on

- [Finite-dimensional law of a Markov semigroup from a starting point](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-chain-law.md)
- [Natural filtration of a process](../../../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [The last transition on a past cylinder](last-transition-on-a-past-cylinder.md)
- [Dynkin's π–λ theorem](../../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Uniqueness of the conditional expectation](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- C. R. Shalizi with A. Kontorovich, [*Almost None of the Theory of Stochastic Processes*](https://stat.cmu.edu/~cshalizi/almost-none/v0.1.1/almost-none.pdf), version 0.1.1, 3 July 2010, §8.2, forward proof of Theorem 106, (8.7)–(8.12), pp. 63–64, for strictly increasing times; §8.3, Definition 109, p. 65.
