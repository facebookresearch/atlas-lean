# Starr's approximate equilibrium theorem for non-convex economies

Consider $m \ge 1$ consumers and $\ell \ge 1$ commodities, a price vector $p$, endowments $\omega_1, \dots, \omega_m \in \mathbb{R}^\ell_+$, and for each consumer $i$ a nonempty compact demand set $D_i(p) \subseteq \mathbb{R}^\ell_+$, which need not be convex. Suppose that $p$ is an equilibrium price of the convexified economy, that is,

$$
0 \in \sum_{i=1}^m \bigl(\operatorname{conv} D_i(p) - \omega_i\bigr),
$$

and that each $D_i(p)$ is contained in a closed Euclidean ball of radius $L \ge 0$. Then there are $x_i \in D_i(p)$ for $i = 1, \dots, m$ with

$$
\Bigl\lVert \sum_{i=1}^m x_i - \sum_{i=1}^m \omega_i \Bigr\rVert \le \sqrt{\min(\ell, m)}\, L .
$$

In particular, with $L$ and $\ell$ fixed, the aggregate excess demand per consumer is at most $\sqrt{\ell}\, L / m$, which tends to $0$ as the number $m$ of consumers grows.

## Remarks

Non-convex preferences can destroy the existence of competitive equilibrium, but the damage does not grow with the size of the economy: at an equilibrium price of the convexified economy, an actual choice from every demand set misses market clearing by an amount bounded independently of the number of consumers.

## Expansion

1. *Shapley–Folkman.* Since $\sum_i \omega_i \in \sum_i \operatorname{conv} D_i(p) = \operatorname{conv} \sum_i D_i(p)$, the Shapley–Folkman lemma gives $y_i \in \operatorname{conv} D_i(p)$ with $\sum_i y_i = \sum_i \omega_i$ and $y_i \in D_i(p)$ for all $i$ outside a set $I$ of at most $\min(\ell, m)$ indices.
2. *Finite representations.* For $i \in I$, Carathéodory's theorem writes $y_i$ as a convex combination of finitely many points of $D_i(p)$.
3. *Variance bound.* For $i \in I$, let $X_i$ be a random point of $D_i(p)$ with mean $y_i$, taking the weights of that convex combination as probabilities, with $X_i$ independent across $i$. If $D_i(p)$ lies in a ball of radius $L$ centered at $c_i$, then $\mathbb{E}\lVert X_i - y_i \rVert^2 \le \mathbb{E}\lVert X_i - c_i \rVert^2 \le L^2$. By independence, $\mathbb{E}\lVert \sum_{i \in I} (X_i - y_i) \rVert^2 \le \min(\ell, m) L^2$, so some realization of the $X_i$ achieves the bound; for $i \notin I$ put $x_i = y_i \in D_i(p)$.

## Depends on

- [Shapley–Folkman lemma](../../../../Analysis/convex-analysis-and-variations/shapley-folkman-lemma/shapley-folkman-lemma.md)

## Proof depends on

- [Carathéodory's convexity theorem](../../../../Analysis/convex-analysis-and-variations/caratheodory-convexity-theorem.md)

## Sources

- Ross M. Starr, "Quasi-Equilibria in Markets with Non-Convex Preferences", *Econometrica* 37(1):25–38, 1969, [doi:10.2307/1909201](https://doi.org/10.2307/1909201): Appendix 2 states and proves the Shapley–Folkman theorem, which bounds the squared distance by the sum of the $\min(m, n)$ largest squared radii of the smallest closed balls containing the sets ($n$ the number of commodities), and Starr's corollary with inner radii; Theorem 2 of Section 5 applies the corollary to excess demand sets. The bound above is the Appendix 2 form with every radius at most $L$.
