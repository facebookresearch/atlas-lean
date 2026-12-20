# An exhaustion by compact sets fixed by the relative holomorphic hull

Let $U\subsetneq\mathbb C^n$ be a holomorphically convex domain, and fix $p\in\partial U$. For a nonempty compact set $C\subset U$, write $\widehat C_U$ for the set of all $z\in U$ such that $|f(z)|\le\sup_{w\in C}|f(w)|$ for every holomorphic function $f:U\to\mathbb C$.

There is a compact exhaustion $K_1\subsetneq K_2\subsetneq\cdots$ of $U$ with $\widehat{K_j}_U=K_j$ for every $j$. Every compact subset of $U$ lies in one of these sets. The stages can be chosen so that there are points $p_j\in K_j\setminus K_{j-1}$ for $j\ge2$ with $p_j\to p$. The hull is taken relative to the same domain $U$ at every stage.

## Depends on

- [Pseudoconvex domains](is-pseudoconvex-domain.md): use the holomorphic-convexity formulation: in particular the relative hull of a compact subset is compact in the domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the test functions are complex differentiable at every point of the open domain.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): each test uses its own supremum of moduli on the given compact set.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the exhaustion must eventually contain every compact subset, not just every individual point.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the limit lies on the boundary of the open domain.

## Proof depends on

- [Ends of locally compact spaces](../../../../Topology/compactness/ends-of-locally-compact-spaces.md): start with an ordinary compact exhaustion $C_j$ of $U$ and put $K_1=\widehat{C_1}_U$ for a nonempty first stage. After choosing $p_j$ outside $K_{j-1}$, choose $m\ge j$ so that the interior of $C_m$ contains $K_{j-1}\cup\{p_j\}$, and put $K_j=\widehat{C_m}_U$. This is possible since the interiors in an ordinary compact exhaustion form an increasing open cover. These hulls are compact by holomorphic convexity. For each test function its supremum is unchanged by taking a hull: the defining inequalities give one bound and inclusion gives the other. Taking a second hull thus adds no points.
- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../../Topology/topological-spaces/closure-neighbourhood-characterization.md): the previous compact stage is closed in $\mathbb C^n$ and misses $p$. Inside its complement choose a ball about $p$ of radius less than $1/j$. The ball meets $U$; choose $p_j$ in this intersection. It is outside the preceding stage, is included in the new hull, and the radii force convergence to $p$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=101), v4.5 (December 9, 2026), §2.6, proof of Theorem 2.6.3, implication (iii) ⇒ (i), printed p. 101, from the choice of nested hulls through the choice of the sequence tending to the boundary point. The relative hull and holomorphic convexity are Definition 2.6.1 on [p. 98](https://www.jirka.org/scv/scv.pdf#page=98).
