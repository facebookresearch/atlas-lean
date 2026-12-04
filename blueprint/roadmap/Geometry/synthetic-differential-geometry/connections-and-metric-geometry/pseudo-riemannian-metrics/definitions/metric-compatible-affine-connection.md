# Compatibility of an affine connection with a quadratic form

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

An affine connection $\lambda$ is compatible with a quadratic differential
form $g$ if, for $x\sim y$ and $z_1,z_2\sim x$,
$$g(z_1,z_2)=g(\lambda(x,y,z_1),\lambda(x,y,z_2)).$$
The transported pair is second-neighbouring. The form may be degenerate,
and compatibility alone does not assert symmetry or flatness of $\lambda$.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Quadratic differential forms](quadratic-differential-form.md) — `af_3813c71006994cd35e5b1a0e`
- [Affine connections](../../affine-connections/affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [First-monad transport of an affine connection](../../affine-connections/definitions/affine-transport-maps.md) — `af_9f074a2f2ebf86caf2d9c0ec`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Affine connections preserve the adjacent neighbour relations](../../affine-connections/supporting-results/affine-neighbour-preservation.md) — `af_a02a8a10575125f7fc957fb6`
- [Properties of the neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, compatibility preceding Theorem 8.1.4. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
