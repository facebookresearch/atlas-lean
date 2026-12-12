# Global holomorphic labels for slice zeros over a simply connected base

Let $U'\subseteq\mathbb C^{n-1}$ be a simply connected domain, let $D\subseteq\mathbb C$ be a domain, and let $f:U'\times D\to\mathbb C$ be holomorphic. Suppose a fixed positive integer $m$ counts the distinct zeros in $D$ of $w\mapsto f(z',w)$ for every $z'\in U'$. A repeated zero counts as one point here.

Then there are holomorphic maps $\alpha_1,\ldots,\alpha_m:U'\to D$ such that for every parameter $z'$, their values are pairwise distinct and

$$\{w\in D:f(z',w)=0\}=\{\alpha_1(z'),\ldots,\alpha_m(z')\}.$$

The same labels work on the whole parameter domain; they need not be chosen anew in each neighborhood.

## Depends on

- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): simple connectivity is required of the parameter domain, not of the slice domain.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a nonempty connected open set.
- [Analytic On Nhd iff differentiable On of finite Dimensional](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): holomorphy in the parameter variables is complex differentiability on the open base.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): fixing the first coordinate $z'$ selects the slice with variable $w$.

## Proof depends on

- [Dom Restrict connected Component](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/dom-restrict-connected-component.md): once the local holomorphic labels are available, their disjoint graphs make the projection of the zero set an $m$-sheeted covering. Its total space is locally homeomorphic to the open base, hence locally connected. Restrict this covering to each connected component.
- [Is Homeomorph of locally Path Connected Space](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/is-homeomorph-of-locally-path-connected.md): each such component maps homeomorphically onto the simply connected, locally path-connected base. Its inverse picks exactly one point over every parameter. The second coordinate agrees locally with a holomorphic label, so is holomorphic. At any one parameter the fiber has $m$ points, giving exactly $m$ components.

## Expansion

Attach the local holomorphic labeling of all distinct slice zeros at constant geometric count (Lebl, Proposition 6.3.2, p. 177), used to identify the projection locally as disjoint graphs.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=177), v4.5 (December 9, 2026), §6.3, Proposition 6.3.2 and the paragraph immediately following it, printed p. 177. The proposition gives local labels; the following paragraph states that they can be continued globally on a simply connected base.
