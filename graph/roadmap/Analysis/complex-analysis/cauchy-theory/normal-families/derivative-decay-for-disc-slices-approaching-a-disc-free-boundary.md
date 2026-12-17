# Derivative decay for holomorphic discs approaching a disc-free boundary

Let $V\subset\mathbb C^m$ be a bounded domain, $m\ge1$, whose boundary contains no analytic disc: every holomorphic map from the open unit disc $\mathbb D$ into $\mathbb C^m$ with image in $\partial V$ is constant. Let $g_j:\mathbb D\to V$ be holomorphic. Suppose that for each fixed $\zeta\in\mathbb D$, every subsequential limit of $g_j(\zeta)$ belongs to $\partial V$.

Every subsequence of $(g_j)$ has a further subsequence converging uniformly on compact subsets of $\mathbb D$ to a constant map with value in $\partial V$. The componentwise complex derivatives of the **whole sequence** converge to zero uniformly on compact subsets: for each compact $K\subset\mathbb D$ and $\varepsilon>0$, eventually $\|g_j'(\zeta)\|_2<\varepsilon$ for all $\zeta\in K$. The boundary condition is pointwise; it does not prescribe the same constant for different subsequences.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the source of each slice and of any limiting analytic disc is the open unit disc; no values on its circle are required.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): cluster values are taken in the ambient complex Euclidean space, not in the relative topology of the target domain.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): uniform decay is asserted on each compact subset of the interior of the source disc.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): evaluating the complex derivative at $1\in\mathbb C$ gives the vector of component derivatives.

## Proof depends on

- [A uniformly bounded sequence on an open set is locally uniformly bounded](is-locally-uniformly-bounded-on-of-foral.md): boundedness of the target bounds every scalar component, independently of the index and the point of the disc. This local uniform boundedness persists upon taking any subsequence.
- [Montel's theorem](montel.md): start with an arbitrary subsequence and extract successively for its $m$ scalar components. There are only finitely many extractions, so all components converge on compact subsets along the last subsequence. Their limits form a holomorphic map $g$. For each $\zeta$, $g(\zeta)$ is a subsequential limit of $g_j(\zeta)$, hence is in $\partial V$. The absence of analytic discs there forces $g$ to be constant.
- [Weierstrass convergence theorem for derivatives](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): on the extracted subsequence the derivatives converge locally uniformly to the derivative of the constant map, which is zero. If uniform decay failed on a compact $K$, some $\varepsilon>0$, subsequence $j_\ell$ and points $\zeta_\ell\in K$ would satisfy $\|g_{j_\ell}^{\prime}(\zeta_\ell)\|_2\ge\varepsilon$ for every $\ell$. Extracting from this subsequence gives uniform convergence to zero on the same compact set, a contradiction.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=35), v4.5 (December 9, 2026), §1.4, proof of Theorem 1.4.4, pp. 35–36. The proof extracts limits of bounded holomorphic slices, places them on the sphere, uses the absence of analytic discs there and passes to derivatives. [Theorem 1.4.8, p. 36](https://www.jirka.org/scv/scv.pdf#page=36) states the corresponding product-domain obstruction for bounded targets with disc-free boundary; its full proof is posed as Exercise 1.4.5. The statement here isolates the normal-family step with its pointwise boundary hypothesis; it does not assume a map continuous up to the boundary.
