# Increment bound and continuous modification on the simplex

Let $K \ge 2$ and let $\Delta_{K-1} = \{x \in [0,1]^K : \sum_i x_i = 1\}$ be the closed simplex. Under the [canonical path measure of the neutral $K$-allele Wright–Fisher process](k-allele-transition-kernel-and-canonical-path-me.md) $P_x$, $x \in \Delta_{K-1}$, the coordinate process $X = (X^1, \dots, X^K)$ satisfies

$$\mathbb E_x\bigl[(X^i_t - X^i_s)^4\bigr] \le C_K\, |t - s|^2 \qquad \text{for all } s, t \ge 0 \text{ and } i = 1, \dots, K,$$

with a constant $C_K$ computed from the simplex generator applied to the polynomials $y \mapsto (y_i - x_i)^4$. By Kolmogorov's continuity theorem applied to each real coordinate, $X$ has a modification with continuous paths, and since each $X_t$ lies in $\Delta_{K-1}$ almost surely and $\Delta_{K-1}$ is closed, the modification can be taken $\Delta_{K-1}$-valued.

## Depends on

- [Standard simplex of weights on $K$ points](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [K-allele transition kernel and canonical path measure on the simplex](k-allele-transition-kernel-and-canonical-path-me.md)
- [$K$-allele Wright–Fisher generator](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [Neutral generator with parent-independent mutation](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Proof depends on

- [Neutral K-allele semigroup on the simplex via multinomial duality](../wright-fisher-semigroup-and-moment-duality/neutral-k-allele-semigroup-on-the-simplex-via-mu.md)
- [Integral identity for a strongly continuous contraction semigroup on the generator domain](../../../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)
- [Ordered finite-dimensional laws of the Markov path measure](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-ordered-path-measure.md)
- [Last-step transition kernel of a finite-dimensional Markov law](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-init-last-finite-chain-law-snoc.md)
- [Kolmogorov increment condition with exponents $p = 4$ and $q = 2$](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/processes-satisfying-the-kolmogorov-increment-co/the-kolmogorov-condition-for-a-process.md)
- [Kolmogorov–Chentsov continuous-modification theorem for real processes indexed by nonnegative times](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/exists-continuous-modification.md)
- [Closedness of the standard simplex](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-closed-simplex.md)

## Expansion

A full proof page must still establish:

- the values of the simplex generator on $y \mapsto (y_i - x_i)^2$ and $y \mapsto (y_i - x_i)^4$ and the bound $\mathbb E_x[(X^i_h - x_i)^4] \le C_K h^2$ with an explicit $C_K$ uniform in $x$, $i$ and $h \ge 0$;
- a single event of full $P_x$-measure on which the continuous coordinate modifications form a point of $\Delta_{K-1}$ at every time.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 10, <https://doi.org/10.1002/9780470316658>
