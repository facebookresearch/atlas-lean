# First-monad transport of an affine connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

The transport associated to $\lambda$ is
$$P_{yx}:M_1(x)\to M_1(y),\qquad P_{yx}(z)=\lambda(x,y,z)\quad(x\sim y).$$
It is a pointed map, taking $x$ to $y$. The adjacent-neighbour theorem supplies
the target membership needed for this construction. Invertibility is a separate result.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](../affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [The neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md) — `af_dc92adaa07dd3433fde5ea25`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Affine connections preserve the adjacent neighbour relations](../supporting-results/affine-neighbour-preservation.md) — `af_a02a8a10575125f7fc957fb6`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, (2.3.14). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
