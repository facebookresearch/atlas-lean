# Ball covers for moment-curve decoupling

Fix an integer $n\ge 2$, a scale $0<\delta\le 1$ and real numbers $s\le r$. Write $B^r$ for a Euclidean ball in $\mathbb R^n$ of radius $\delta^{-r}$.

A local cover $\mathcal B_s(B^r)=(B_j^s)_{j\in J}$ at scale $s$ is a family of balls of radius $\delta^{-s}$ indexed by a finite nonempty set $J$. Each ball must lie in $2B^r$, the concentric ball of twice the radius. Require

$$
B^r\subseteq\bigcup_{j\in J} B_j^s,
\qquad
\bigl|\{j\in J:x\in B_j^s\}\bigr|\le C
\quad(x\in\mathbb R^n).
$$

Count indices, including repeated balls, in both the overlap and the cardinality. The bound $C$ is independent of $\delta$ and the ball being covered. At $s=r$ use the singleton $\mathcal B_r(B^r)=\{B^r\}$.

For successive covers, fix a finite decreasing list of radii. At each step from radius $R$ to radius $a<R$, take a maximal $a/2$-separated set of centers in the parent ball and use the balls of radius $a$ about those centers. Fix the choice on the parent centered at the origin and translate it to every parent of radius $R$ at this step. A descendant is indexed by its full path from the parent. For a cover between nonconsecutive levels use all such paths, without identifying coincident endpoints. In the iteration the depth is bounded independently of $\delta$, and successive radii decrease by at least a factor of two.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): use Euclidean distance.
- [Non-strictly separated sets](../../../Topology/general-topology/is-separated.md): distinct centers in one parent are at least $a/2$ apart, with maximality under inclusion.
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md): the overlap count.
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the radii.

## Proof depends on

None.

## Sources

- J. Bourgain, C. Demeter and L. Guth, [*Proof of the main conjecture in Vinogradov's mean value theorem for degrees higher than three*](https://arxiv.org/pdf/1512.01565v3#page=17), §2, p. 3 (uniform constants and cardinality), §6, Theorem 6.6, pp. 10–11 (the tiles covering the small balls lie in $4B$), and §8, pp. 17 and 19–22 (the cover, equal-scale notation and successive averages). The $2B$ restriction, translated center sets and path indexing specify the local covers used here; the paper does not prescribe this construction. The [arXiv listing](https://arxiv.org/abs/1512.01565v3), read 19 December 2026, identifies v3 of 1 April 2016 as the final version accepted for the Annals of Mathematics.
