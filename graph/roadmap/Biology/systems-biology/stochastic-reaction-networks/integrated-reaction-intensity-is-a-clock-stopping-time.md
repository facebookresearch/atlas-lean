# Integrated reaction intensity is a clock stopping time

Consider $d$ species and $K$ reactions. Let $Y_1,\dots,Y_K$ be independent [unit-rate Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md), let $\nu_1,\dots,\nu_K\in\mathbb Z^d$ be reaction vectors, and let $\lambda_j:\mathbb R^d\to[0,\infty)$ be intensity functions. Suppose that $X(0)$ is deterministic and that $X$ satisfies the random time-change equation

$$
X(t)=X(0)+\sum_{j=1}^K\nu_j
Y_j\left(\int_0^t\lambda_j(X(s)) ds\right),\qquad t\ge0.
$$

For a fixed $k\in\lbrace1,\dots,K\rbrace$ and clock time $u\ge0$, define

$$
\mathcal F_u^k=
\sigma\left(
\lbrace Y_j(r):1\le j\le K,\ j\ne k,\ r\ge0\rbrace
\cup
\lbrace Y_k(s):0\le s\le u\rbrace
\right).
$$

For every fixed $t\ge0$, the integrated intensity

$$
\tau_k(t)=\int_0^t\lambda_k(X(s)) ds
$$

is a [stopping time](../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) for $(\mathcal F_u^k)_{u\ge0}$: for every $u\ge0$,

$$
\lbrace\tau_k(t)\le u\rbrace\in\mathcal F_u^k.
$$

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Filtrations and stopping times](../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md)
- [Jump rates of a Poisson time change](../../../Probability/markov-chains/density-dependent-markov-chains/jump-rates-of-a-poisson-time-change.md)

## Proof depends on

- The inverse-clock construction and its claimed $\mathcal F_u^k$-adaptedness in the source's stopping-time proof.

## Expansion

- Specify an inverse-clock convention at plateaux caused by zero intensity, including when the total integrated intensity is finite or equals the chosen clock time.
- Establish the claimed measurability of the inverse clock for the stated filtration.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, Error analysis of tau-leap simulation methods, Ann. Appl. Probab. 21 (2011), 2226–2262, Section 3.1, Lemma 3.1 and equation (3.4). <https://doi.org/10.1214/10-AAP756>
