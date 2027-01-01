# Finite laws after a measurable path modification

Let $E$ be a compact metric space with its Borel sets. Let $(K_u)_{u\ge 0}$ be Markov kernels on $E$ satisfying $K_{u+v}=K_u K_v$ for all $u,v\ge 0$, with $K_u$ applied first. Fix $x\in E$. Use the [path measure](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md) $P_x$ on $E^{[0,\infty)}$ with the product $\sigma$-field.

Suppose each $X_u$ is a measurable map from this path space to $E$ and $X_u(\omega)=\omega(u)$ for $P_x$-almost every $\omega$, for each fixed $u\ge 0$. The exceptional set may depend on $u$.

**Lemma.** For every $m\ge 1$ and $0\le t_1 < \cdots < t_m$, the law of $(X_{t_1},\ldots,X_{t_m})$ under $P_x$ is the [finite chain law](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-chain-law.md)

$$
K_{t_1}(x,dy_1)\,K_{t_2-t_1}(y_1,dy_2)\cdots K_{t_m-t_{m-1}}(y_{m-1},dy_m).
$$

For $m=1$ only the first factor is present. In particular, the law at time zero is $K_0(x,\cdot)$, not necessarily $\delta_x$. For the empty list the law is the point mass on the empty tuple.

## Depends on

- [Path-space measure of a Markov semigroup](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)
- [Finite-dimensional law of a Markov semigroup from a starting point](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-chain-law.md)

## Proof depends on

- [Finite-dimensional laws of modifications](finite-dimensional-laws-of-modifications.md)
- [Ordered finite projections of the Markov path measure](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-ordered-path-measure.md)

## Expansion

Identify the law in the given order of the tuple without assuming that the coordinate agreements hold simultaneously over the entire time axis.

## Sources

- C. R. Shalizi with A. Kontorovich, [*Almost None of the Theory of Stochastic Processes*](https://stat.cmu.edu/~cshalizi/almost-none/v0.1.1/almost-none.pdf), version 0.1.1, 3 July 2010, Theorem 106, (8.7)–(8.12), pp. 63–64, for the finite laws at strictly increasing times (not read; unverified).
