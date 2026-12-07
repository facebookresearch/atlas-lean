# Local MV roots coincide with balance points

This page characterizes the local minimum-variance roots of an unrooted tree with edge lengths. It asks which points of the tree are stationary minima of the variance of root-to-tip distances, in terms of how the leaf distances compare across each edge through the point.

**Setting.** Let $G$ be an unrooted tree with positive edge lengths and leaf set $L = \{1, \dots, n\}$.
Every point $p$ of $G$ (a vertex, or a point at distance $x$ along an edge) defines a rooting of $G$.
Write $d_i(p)$ for the path length from leaf $i$ to $p$ and

$$\operatorname{mean}(p) = \frac{1}{n} \sum_{i \in L} d_i(p), \qquad \operatorname{var}(p) = \frac{1}{n} \sum_{i \in L} \bigl(d_i(p) - \operatorname{mean}(p)\bigr)^2 .$$

A point $p_0$ is a **local MV** (local minimum-variance root) if the directional derivative of
$\operatorname{var}$ at $p_0$ vanishes in every direction and its second derivative is non-negative.
In a rooting of $G$, write $p(u)$ for the parent of a vertex $u$, $\mathrm{Cld}(u)$ for the set of leaves
descending from $u$ and $|u|$ for the number of these leaves. A point $p$ is a **balance point** if
for every edge $(p(u), u)$ containing $p$ (endpoints included), the leaves descending from $u$ and the
remaining leaves have equal mean distance to $p$:

$$\frac{1}{|u|} \sum_{i \in \mathrm{Cld}(u)} d_i(p) = \frac{1}{n - |u|} \sum_{i \notin \mathrm{Cld}(u)} d_i(p).$$

**Proposition.** A point is a local MV if and only if it is a balance point.

## Depends on

None.

## Proof depends on

None.

## Expansion

Moving $p$ a distance $x$ along an edge $(u, v)$ toward $v$ shortens the distances of the $|v|$ leaves below $v$ by $x$ and
lengthens the other $n - |v|$ by $x$. Differentiating $\operatorname{var}$ along the edge gives a
quantity proportional to the difference of the two group means, so a stationary point is exactly a
balance point; convexity on each edge makes stationary points minima.

## Sources

- U. Mai, E. Sayyari, S. Mirarab, "Minimum variance rooting of phylogenetic trees and implications for
  species tree reconstruction", PLoS ONE 12 (2017) e0182238, Proposition 1,
  <https://doi.org/10.1371/journal.pone.0182238> (PMC5553649).
