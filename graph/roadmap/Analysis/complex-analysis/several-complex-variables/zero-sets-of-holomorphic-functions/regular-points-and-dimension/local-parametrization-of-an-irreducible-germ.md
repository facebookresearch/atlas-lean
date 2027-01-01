# Local parametrization of an irreducible analytic germ

Suppose that $(X,0)$ is an irreducible [germ](../irreducible-germs-and-plane-branches/reducibility-of-an-analytic-set-germ.md) at the origin of a [complex analytic subvariety](analytic-subvariety-of-an-open-set.md) of an open subset of $\mathbb C^n$. Let $X$ also stand for a representative of this germ, with $0\in X$, and let $k=\dim_0X$ be its [local dimension](dimension-and-pure-dimension.md) at the origin. After a suitable invertible complex linear change of the coordinates of $\mathbb C^n$, write $\pi:\mathbb C^n\to\mathbb C^k$, $\pi(z)=(z_1,\dots,z_k)$, for the map keeping the first $k$ coordinates. Then there are open sets $U'\subseteq\mathbb C^k$ and $D\subseteq\mathbb C^{n-k}$ with $0\in U=U'\times D$, and a complex analytic subvariety $E$ of $U'$ with $E\ne U'$, called the discriminant set, for which $X\cap U$ is a complex analytic subvariety of $U$, no point of $U'\times\partial D$ is a limit point of $X\cap U$, and the following hold.

1. The set $X'=(X\cap U)\setminus\pi^{-1}(E)$ is [connected](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md) and [dense](../../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md) in $X\cap U$, and it is a complex manifold of dimension $k$: each of its points is a [regular point](regular-point-as-a-holomorphic-graph.md) of $X\cap U$ of dimension $k$.
2. For some integer $m$, the restriction $\pi:X'\to U'\setminus E$ is a covering map with $m$ sheets: every point of $U'\setminus E$ has an open neighborhood $V\subseteq U'\setminus E$ such that $X'\cap\pi^{-1}(V)$ is the union of $m$ pairwise disjoint open subsets of $X'$, each mapped homeomorphically onto $V$ by $\pi$.
3. The restriction $\pi:X\cap U\to U'$ is [proper](../../../proper-holomorphic-maps-from-products/proper-map-by-compact-preimages.md): the preimage in $X\cap U$ of every compact subset of $U'$ is compact.

## Depends on

- [Reducibility and irreducibility of an analytic set germ](../irreducible-germs-and-plane-branches/reducibility-of-an-analytic-set-germ.md)
- [Complex analytic subvariety of an open set](analytic-subvariety-of-an-open-set.md)
- [Local dimension, dimension and pure dimension of an analytic set](dimension-and-pure-dimension.md): the dimension of the germ is the local dimension of a representative at the origin.
- [Regular and singular points of a complex analytic subvariety](regular-point-as-a-holomorphic-graph.md)
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)
- [Dense subset](../../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Properness by compact inverse images](../../../proper-holomorphic-maps-from-products/proper-map-by-compact-preimages.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source gives no proof of the general case (p. 194). It says its earlier results essentially give the case of pure codimension one, and it poses that case, from its Theorem 6.3.3, as Exercise 6.7.4. A good expansion adds the steps of a proof of the general case from a source that proves it.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), used under the CC BY-SA 4.0 licence, one of the two it is offered under: §6.7, Theorem 6.7.4, p. 194, stated there without proof in general; Exercise 6.7.4, p. 194. In item 1, a complex manifold of dimension $k$ is meant as in Definition 6.5.5, p. 185: a subvariety, here $X'$ in the open set $U\setminus\pi^{-1}(E)$, all of whose points are regular of dimension $k$; as $X'$ is open in $X\cap U$, these are regular points of $X\cap U$. Item 2 spells out the standard notion of a covering map with $m$ sheets; item 3 uses properness as in Definition 1.4.3, p. 33. The condition $E\ne U'$ reads the book's proper subvariety; its Definition 6.5.1, p. 182, also asks $E\ne\emptyset$, which makes no difference when $k\ge1$ and cannot hold when $k=0$.
