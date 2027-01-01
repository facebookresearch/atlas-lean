# A proper domain of holomorphy is holomorphically convex

**Theorem (Cartan–Thullen, forward implication; Lebl, Theorem 2.6.3).** Let $U\subsetneq\mathbb C^n$ be a domain of holomorphy. Then $U$ is holomorphically convex.

## Depends on

- [Domain of holomorphy in complex coordinate space](domain-of-holomorphy.md)
- [Holomorphic convexity](../is-pseudoconvex-domain.md)

## Proof depends on

- [Holomorphic hull of a compact subset](../cartan-thullen-criterion/relative-holomorphic-hull.md)
- [Holomorphic hulls preserve boundary distance in a domain of holomorphy](../cartan-thullen-criterion/holomorphy-implies-boundary-distance.md)
- [Boundary-distance preservation implies holomorphic convexity](../cartan-thullen-criterion/boundary-distance-implies-holomorphic-convexity.md)

## Proof

Let $K$ be a nonempty compact subset of $U$ and set $d=\operatorname{dist}(K,\partial U)>0$, using Euclidean distance. Suppose there are $p\in\widehat K^{\,U}$ and $b\in\partial U$ with $\|p-b\|<d$. Choose unitary coordinates in which $b-p$ lies along the first coordinate axis. Let $\Delta$ be the open polydisc centered at $0$ with first radius $r_1$ satisfying $\|p-b\|<r_1<d$ and remaining positive radii $r_2,\ldots,r_n$ small enough that $\sum_{j=1}^n r_j^2<d^2$. Then $b\in p+\Delta$. The set $K+\overline{\Delta}=\{q+w:q\in K,\ w\in\overline{\Delta}\}$ is compact and contained in $U$: each displacement $w$ has norm less than $d$, so the segment from $q$ to $q+w$ cannot meet $\partial U$.

For $f\in\mathcal O(U)$, let $M$ be the maximum of $|f|$ on $K+\overline{\Delta}$. Cauchy's estimates bound the Taylor coefficient of multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ at every center $q\in K$ by $M/(r_1^{\alpha_1}\cdots r_n^{\alpha_n})$ in modulus. Each coefficient is a holomorphic derivative divided by a constant and hence is holomorphic as a function of the center. The hull inequality therefore gives the same bound at $p$. The Taylor series of each $f$ at $p$ converges throughout $p+\Delta$ and agrees with $f$ on a sufficiently small polydisc about $p$ contained in $U$. Thus all holomorphic functions on $U$ extend from that common neighborhood to $p+\Delta$, which contains $b\notin U$. This contradicts the domain-of-holomorphy hypothesis.

It follows that the hull stays at distance at least $d$ from $\partial U$, and the distance is exactly $d$ because $K\subseteq\widehat K^{\,U}$. Applying the hull inequality to each coordinate function gives $|z_j|\leq\max_{q\in K}|q_j|$ for every $z\in\widehat K^{\,U}$ and $1\leq j\leq n$, so the hull is bounded. Its closure in $\mathbb C^n$ is therefore compact and, being contained in $\overline U$ and disjoint from $\partial U$, lies in $U$. This proves holomorphic convexity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, Theorem 2.6.3(i) ⇒ (ii) ⇒ (iii), pp. 100–101.
