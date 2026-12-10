# The global MV root is a local MV root

This page relates two notions of minimum-variance root of an unrooted tree with edge lengths: the point that minimizes the variance of root-to-tip distances over the whole tree, and the points where that variance is locally minimal.

**Setting.** Let $G$ be an unrooted tree with positive edge lengths and leaf set $L = \{1, \dots, n\}$.
Every point $p$ of $G$ (a vertex, or a point at distance $x$ along an edge) defines a rooting of $G$.
Write $d_i(p)$ for the path length from leaf $i$ to $p$ and

$$\operatorname{mean}(p) = \frac{1}{n} \sum_{i \in L} d_i(p), \qquad \operatorname{var}(p) = \frac{1}{n} \sum_{i \in L} \bigl(d_i(p) - \operatorname{mean}(p)\bigr)^2 .$$

A point $p_0$ is a **local MV** (local minimum-variance root) if the directional derivative of
$\operatorname{var}$ at $p_0$ vanishes in every direction and its second derivative is non-negative; a
**global MV** minimizes $\operatorname{var}$ over all points of $G$.

**Proposition.** On every tree $G$, the global MV is one of the local MVs.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence follows from continuity of $\operatorname{var}$ on the compact tree, and a global minimum is
in particular local.

## Sources

- U. Mai, E. Sayyari, S. Mirarab, "Minimum variance rooting of phylogenetic trees and implications for
  species tree reconstruction", PLoS ONE 12 (2017) e0182238, Materials and methods, proof of Theorem 1
  (correctness of Algorithm 1), <https://doi.org/10.1371/journal.pone.0182238> (PMC5553649).
