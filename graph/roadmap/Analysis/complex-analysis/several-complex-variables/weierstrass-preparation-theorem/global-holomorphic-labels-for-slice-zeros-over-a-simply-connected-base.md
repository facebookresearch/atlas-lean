# Global holomorphic labels for slice zeros over a simply connected base

Let $U'\subseteq\mathbb C^{n-1}$ be a simply connected domain, let $D\subseteq\mathbb C$ be a domain, and let $f:U'\times D\to\mathbb C$ be holomorphic. Suppose a fixed positive integer $m$ counts the distinct zeros in $D$ of $w\mapsto f(z',w)$ for every $z'\in U'$. A repeated zero counts as one point here.

Then there are holomorphic maps $\alpha_1,\ldots,\alpha_m:U'\to D$ such that for every parameter $z'$, their values are pairwise distinct and

$$\{w\in D:f(z',w)=0\}=\{\alpha_1(z'),\ldots,\alpha_m(z')\}.$$

The same labels work on the whole parameter domain; they need not be chosen anew in each neighborhood.

## Depends on

- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): simple connectivity is required of the parameter domain, not of the slice domain.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a nonempty connected open set.
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md): holomorphy means complex Fréchet differentiability at every point of the indicated open set.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): fixing the first coordinate $z'$ selects the slice with variable $w$.
- [Geometrically distinct zeros on a vertical slice](slice-zeros-and-contour-moments/zeros-on-a-vertical-slice.md): the number $m$ counts points, not multiplicities.

## Proof depends on

- [Local holomorphic labels at a constant number of distinct slice zeros](slice-zeros-and-contour-moments/local-labels-at-constant-geometric-count.md): over an open neighborhood $V$ in the base, the local factorization lists all $m$ zeros. Use the graphs of these labels as sheets of the projection $p:Z\to U'$ from the zero set $Z=\{(z',w):f(z',w)=0\}$.
- [Continuity at a point of Fréchet differentiability](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/continuity.md): the local labels are continuous.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): give $Z$ the topology induced from the product.
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md): each graph is closed in $p^{-1}(V)$, as the agreement set of the second coordinate and a label composed with $p$.
- [A finite union of closed sets is closed](../../../../Topology/topological-spaces/open-and-closed-sets/closed-sets-finite-union-closed.md): the complement of a sheet in $p^{-1}(V)$ is the union of the other sheets, so each sheet is open there.
- `IsEvenlyCovered.to_isEvenlyCovered_preimage` converts a local product with a discrete index set into the fiber formulation of `IsCoveringMap`. Here the product coordinates are the parameter and the unique sheet index.
- [A basis of path-connected neighbourhoods](../../../../Topology/general-topology/connectedness/locally-path-connected-spaces/a-basis-of-path-connected-neighbourhoods.md): small open balls in the base are path-connected by `convex_ball` and `Convex.isPathConnected`.
- [A basis of connected open neighbourhoods](../../../../Topology/general-topology/connectedness/locally-connected-spaces/a-basis-of-connected-open-neighbourhoods.md): lift the connected open balls (`Convex.isConnected`) through the sheet homeomorphisms to obtain locally connected $Z$.
- [Dom Restrict connected Component](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/dom-restrict-connected-component.md): restrict $p$ to each connected component of $Z$.
- [Is Homeomorph of locally Path Connected Space](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/is-homeomorph-of-locally-path-connected.md): each component is nonempty and connected (`isConnected_connectedComponent`), so the restriction is a homeomorphism. The components partition $Z$ (`mem_connectedComponent`, `connectedComponent_eq_iff_mem`), and each meets a fixed fiber once.
- `DifferentiableAt.congr_of_eventuallyEq` transfers complex differentiability from a local label to the second coordinate of an inverse section on the neighborhood where the section stays in that sheet.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=177), v4.5 (December 9, 2026), §6.3, Proposition 6.3.2 and the paragraph immediately following it, printed p. 177. The proposition states the local factorization, with proof left to Exercise 6.3.2; the following paragraph states that they can be continued globally on a simply connected base.
- Mathlib, [`IsEvenlyCovered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L39-L41 "IsEvenlyCovered"), [`IsEvenlyCovered.to_isEvenlyCovered_preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L114-L116 "IsEvenlyCovered.to_isEvenlyCovered_preimage"), [`IsCoveringMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L285-L288 "IsCoveringMap").
- Mathlib, [`convex_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Convex.lean#L62-L63 "convex_ball"), [`Convex.isPathConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/PathConnected.lean#L87-L89 "Convex.isPathConnected") and [`Convex.isConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/PathConnected.lean#L92-L94 "Convex.isConnected").
- Mathlib, [`mem_connectedComponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L516-L517 "mem_connectedComponent"), [`isConnected_connectedComponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L544-L545 "isConnected_connectedComponent"), [`connectedComponent_eq_iff_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L583-L585 "connectedComponent_eq_iff_mem").
- Mathlib, [`DifferentiableAt.congr_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Congr.lean#L209-L211 "DifferentiableAt.congr_of_eventuallyEq").
