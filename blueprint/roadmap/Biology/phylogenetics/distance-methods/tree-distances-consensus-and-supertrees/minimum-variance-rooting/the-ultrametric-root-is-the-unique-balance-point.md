# The ultrametric root is the unique balance point

This page treats minimum-variance rooting of a tree whose true rooting is ultrametric, as under a strict molecular clock. It asks which points of the tree are balance points, local minimum-variance roots and the global minimum-variance root.

**Setting.** Let $G$ be an unrooted tree with positive edge lengths and leaf set $L = \{1, \dots, n\}$.
Every point $p$ of $G$ (a vertex, or a point at distance $x$ along an edge) defines a rooting of $G$.
The **true root** of $G$ is the point at which the true rooted phylogeny is rooted. A rooted tree is
**ultrametric** if all its leaves are at equal distance from its root.
Write $d_i(p)$ for the path length from leaf $i$ to $p$ and

$$\operatorname{mean}(p) = \frac{1}{n} \sum_{i \in L} d_i(p), \qquad \operatorname{var}(p) = \frac{1}{n} \sum_{i \in L} \bigl(d_i(p) - \operatorname{mean}(p)\bigr)^2 .$$

A point $p_0$ is a **local MV** (local minimum-variance root) if the directional derivative of
$\operatorname{var}$ at $p_0$ vanishes in every direction and its second derivative is non-negative; a
**global MV** minimizes $\operatorname{var}$ over all points of $G$.
In a rooting of $G$, write $p(u)$ for the parent of a vertex $u$, $\mathrm{Cld}(u)$ for the set of leaves
descending from $u$ and $|u|$ for the number of these leaves. A point $p$ is a **balance point** if
for every edge $(p(u), u)$ containing $p$ (endpoints included), the leaves descending from $u$ and the
remaining leaves have equal mean distance to $p$:

$$\frac{1}{|u|} \sum_{i \in \mathrm{Cld}(u)} d_i(p) = \frac{1}{n - |u|} \sum_{i \notin \mathrm{Cld}(u)} d_i(p).$$

**Proposition.** If $G$ is ultrametric when rooted at its true root, that root is its unique balance point, hence its
unique local MV and global MV.

## Depends on

- [Ultrametric on taxa](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-ultrametric.md)

## Proof depends on

- [Local MV roots coincide with balance points](local-mv-roots-coincide-with-balance-points.md)
- [The global MV root is a local MV root](the-global-mv-root-is-a-local-mv-root.md)

## Expansion

Under a strict clock every leaf is equidistant from the true root, giving zero variance there and
positive variance elsewhere.

## Sources

- U. Mai, E. Sayyari, S. Mirarab, "Minimum variance rooting of phylogenetic trees and implications for
  species tree reconstruction", PLoS ONE 12 (2017) e0182238, Proposition 3,
  <https://doi.org/10.1371/journal.pone.0182238> (PMC5553649).
