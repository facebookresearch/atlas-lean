# A common polydisc that reaches the boundary from a holomorphic hull

Let $U\subsetneq\mathbb C^n$ be a domain and $K$ a nonempty subset whose closure is compact and contained in $U$. Write $\widehat K_U$ for the relative holomorphic hull: it consists of those $p\in U$ for which $|f(p)|\le\sup_{q\in K}|f(q)|$ for every holomorphic $f$ on $U$. Suppose the Euclidean distances satisfy

$$\operatorname{dist}(\widehat K_U,\partial U)<\operatorname{dist}(K,\partial U).$$

Then one can choose $p\in\widehat K_U$ and an open polydisc $D$ centered at $0$ such that $p+D$ contains a point of $\partial U$, while the union $K+D=\bigcup_{q\in K}(q+D)$ has compact closure contained in $U$. The same polyradius works at every center. In particular $p+D$ is a connected open set not contained in $U$, with a neighborhood of $p$ in its overlap with $U$.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): relative compactness concerns the ambient closure; $K$ itself need not be closed.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the polydisc is the product of open complex coordinate discs; the distance between sets is the infimum of the Euclidean distances between their points.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): since $U$ is open, its boundary points are outside $U$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the hull is tested using complex differentiability throughout the open domain.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): each test compares its value at the hull point with the supremum of its modulus on $K$.

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): put $d=\operatorname{dist}(K,\partial U)$. By the strict gap and the definition of the infimum, choose $p\in\widehat K_U$ and $b\in\partial U$ with $\|b-p\|_2<d$; no minimizer on the hull is needed. Enlarge each coordinate modulus $|b_j-p_j|$ by the same sufficiently small $\eta>0$. The resulting positive radii $r_j$ satisfy $R=(\sum_j r_j^2)^{1/2}<d$. For $D=\prod_j\{|v_j|<r_j\}$, this gives $b\in p+D$ and $\|v\|_2\le R$ on $\overline D$.
- [A preconnected set meets the frontier of every set it crosses](../../../../Topology/general-topology/connectedness/inter-frontier-nonempty-of-inter-compl.md): for $q\in K$ and $v\in\overline D$, the segment from $q$ to $q+v$ stays within distance $R<d$ of $q$. It cannot meet $\partial U$ and hence cannot leave $U$. Moreover every $q+v$ has distance at least $d-R$ to $\partial U$ by the triangle inequality.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): $K+D$ is bounded because $\overline K$ and $D$ are bounded. Its closure is compact, lies in $\overline U$, and stays at distance at least $d-R>0$ from $\partial U$ by continuity of the distance function. Thus the closure lies in $U$. The translate $p+D$ is convex, contains $b\notin U$, and contains $p\in U$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=100), v4.5 (December 9, 2026), §2.6, Theorem 2.6.3, first paragraph of the proof of (i) ⇒ (ii) and Figure 2.17, printed p. 100. The relative hull is Definition 2.6.1, p. 98. Lebl allows a unitary rotation before choosing the polydisc; the fixed-coordinate choice is justified by the argument on this page, not asserted in the cited passage.
