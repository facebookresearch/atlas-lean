# Talagrand's characterization of Glivenko-Cantelli classes

A bounded class of functions is Glivenko-Cantelli for a fixed law $P$ exactly when there is no set of positive measure on which the class shatters, at some level, almost every finite sample.

Let $(Z, \mathcal{A}, P)$ be a probability space, $Z_1, Z_2, \dots$ i.i.d. with law $P$, and $F$ a uniformly bounded class of measurable functions satisfying the measurability conditions of the source. A measurable set $A$ with $P(A) > 0$ is a witness of irregularity at levels $\alpha < \beta$ if, for every $n$, for $P^n$-almost every $(z_1, \dots, z_n) \in A^n$ and every $J \subseteq \{1, \dots, n\}$ there is $f \in F$ with $f(z_i) \le \alpha$ for $i \in J$ and $f(z_i) \ge \beta$ for $i \notin J$.

**Theorem (Talagrand).** $F$ is a Glivenko-Cantelli class for $P$, meaning

$$
\sup_{f \in F} \Big| \frac{1}{n}\sum_{i=1}^{n} f(Z_i) - \mathbb{E}_P f \Big| \to 0 \quad \text{almost surely},
$$

if and only if there are no rational levels $\alpha < \beta$ and no witness of irregularity at those levels.

## Expansion

Necessity: on a witness set the empirical process cannot converge since every sign pattern is realized, so a positive fraction of the sample yields deviations of order $\beta - \alpha$. Sufficiency works with separated rational levels $\alpha < \beta$, at which a sample point is recorded only as $f(z_i) \le \alpha$ or $f(z_i) \ge \beta$, and uses Talagrand's combinatorial analysis on random samples, showing that without witnesses the entropy at separated levels is $o(n)$, which together with an entropy condition of Vapnik-Chervonenkis type gives convergence. The raw traces at a single threshold can be exponentially many even for a Glivenko-Cantelli class. A good expansion adds pages for witnesses of irregularity and the reduction to separated levels.

## Depends on

- [Vapnik-Chervonenkis necessary and sufficient entropy condition for uniform convergence](vapnik-chervonenkis-entropy-condition.md)
- [Glivenko–Cantelli theorem](../../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)

## Proof depends on

- [Vapnik-Chervonenkis necessary and sufficient entropy condition for uniform convergence](vapnik-chervonenkis-entropy-condition.md)

## Sources

- Michel Talagrand, *The Glivenko-Cantelli problem*, Annals of Probability 15(3) (1987), main characterization theorem (Section 2). <https://doi.org/10.1214/aop/1176992069>
