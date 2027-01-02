# Derivative decay for holomorphic discs approaching a disc-free boundary

Let $V\subset\mathbb C^m$ be a bounded domain, $m\ge1$, whose boundary contains no analytic disc: every holomorphic map from the open unit disc $\mathbb D$ into $\mathbb C^m$ with image in $\partial V$ is constant. Let $g_j:\mathbb D\to V$ be holomorphic. Suppose that for each fixed $\zeta\in\mathbb D$, every subsequential limit of $g_j(\zeta)$ in $\mathbb C^m$ belongs to $\partial V$, the boundary of $V$ in $\mathbb C^m$.

Every subsequence of $(g_j)$ has a further subsequence converging uniformly on compact subsets of $\mathbb D$ to a constant map with value in $\partial V$. The componentwise complex derivatives of the **whole sequence**, forming the vector $g_j'(\zeta)\in\mathbb C^m$, converge to zero uniformly on compact subsets: for each compact $K\subset\mathbb D$ and $\varepsilon>0$, eventually $\|g_j'(\zeta)\|_2<\varepsilon$ for all $\zeta\in K$. The boundary condition is pointwise; it does not prescribe the same constant for different subsequences.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A uniformly bounded sequence on an open set is locally uniformly bounded](is-locally-uniformly-bounded-on-of-foral.md)
- [Montel's theorem](montel.md)
- [Weierstrass convergence theorem for derivatives](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md)

## Expansion

A good expansion links:

- A page defining an analytic disc in a subset of $\mathbb C^m$, as a nonconstant holomorphic map from $\mathbb D$ with image in that subset.
- Montel's theorem for bounded sequences of holomorphic maps $\mathbb D\to\mathbb C^m$, by extracting successively for the $m$ components.
- The subsequence principle: a sequence of functions converges to $0$ uniformly on a set when every subsequence has a further subsequence that does.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=35), v4.5 (December 9, 2026), §1.4. The setting follows this section: holomorphic slices of a map on a product domain approaching the boundary of the target, in the proof of Theorem 1.4.4, pp. 35–36, and bounded targets whose boundary contains no analytic disc, in [Theorem 1.4.8, p. 36](https://www.jirka.org/scv/scv.pdf#page=36), whose full proof is posed as Exercise 1.4.5.

The main result is derived here.
