# Starr's Approximate Equilibrium Theorem for Non-Convex Economies

Non-convex preferences can destroy the existence of competitive equilibrium, but the damage does not grow with the size of the economy. At an equilibrium price of the convexified economy, the Shapley–Folkman lemma lets all but at most $\ell$ traders choose from their actual demand sets, and the aggregate excess demand of an actual demand choice is bounded independently of the number of traders.

## Statement

Consider an exchange economy with $m$ consumers and $\ell$ commodities, a price vector $p \in \mathbb{R}^\ell_{++}$, endowments $\omega_1, \dots, \omega_m \in \mathbb{R}^\ell_+$, and for each consumer $i$ a nonempty compact demand set $D_i(p) \subseteq \mathbb{R}^\ell_+$, which need not be convex. Suppose that $p$ is an equilibrium price of the convexified economy, that is,

$$
0 \in \sum_{i=1}^m \bigl(\operatorname{conv} D_i(p) - \omega_i\bigr).
$$

Then:

1. *(Shapley–Folkman)* there are $y_i \in \operatorname{conv} D_i(p)$ with $\sum_{i=1}^m y_i = \sum_{i=1}^m \omega_i$ and $y_i \in D_i(p)$ for all but at most $\min(\ell, m)$ indices $i$;
2. *(Shapley–Folkman–Starr bound)* if each $D_i(p)$ is contained in a closed Euclidean ball of radius $L$, there are $x_i \in D_i(p)$ for every $i$ with

    $$
    \Bigl\lVert \sum_{i=1}^m x_i - \sum_{i=1}^m \omega_i \Bigr\rVert \le \sqrt{\min(\ell, m)}\, L .
    $$

In particular, with $L$ and $\ell$ fixed, the excess demand per trader is at most $\sqrt{\ell}\, L / m$, which tends to $0$ as the number of traders grows. If preferences are continuous, complete, transitive and strictly monotone and $\sum_i \omega_i \gg 0$, the convexified economy has a competitive equilibrium price $p \gg 0$ (Starr 1969), so such a price $p$ exists.

## Depends on

- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)

## Proof depends on

- [Existence of Walrasian Equilibrium](../existence-of-competitive-equilibrium/exists-is-walrasian-equilibrium-of-is-ma.md)
- [Kakutani Fixed Point Theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

1. *Shapley–Folkman lemma.* Write $\sum_i \omega_i = \sum_i y_i$ with $y_i \in \operatorname{conv} D_i(p)$, and expand each $y_i$ as a convex combination of points of $D_i(p)$ by Carathéodory's theorem. Viewing the combined representation as a point of a polytope in $\mathbb{R}^{\ell + m}$ and moving to a vertex by linear algebra leaves at most $\ell$ indices whose representation uses more than one point.
2. *Variance bound.* For each of the at most $\min(\ell, m)$ exceptional indices $i$, let $X_i$ be a random point of $D_i(p)$ with mean $y_i$, taking the independent convex-combination weights as probabilities. If $D_i(p)$ lies in a ball of radius $L$ centered at $c_i$, then $\mathbb{E}\lVert X_i - y_i \rVert^2 \le \mathbb{E}\lVert X_i - c_i \rVert^2 \le L^2$. By independence, $\mathbb{E}\lVert \sum_i (X_i - y_i) \rVert^2 \le \min(\ell, m) L^2$, so some realization $x_i$ of the $X_i$ achieves the bound; the remaining consumers keep $x_i = y_i \in D_i(p)$.
3. *Convexified equilibrium.* Replacing each demand correspondence by its convex hull yields convex-valued, upper hemicontinuous demand, and the finite existence argument based on the Kakutani fixed point theorem produces an equilibrium price $p$ of the convexified economy.

## Sources

- Ross M. Starr, "Quasi-Equilibria in Markets with Non-Convex Preferences", *Econometrica* 37(1):25–38, 1969, [doi:10.2307/1909201](https://doi.org/10.2307/1909201).
