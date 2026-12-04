# Torsion-free connections are symmetric

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a manifold affine connection, the following are equivalent:
1. $b_x(y,z)=x$ for every 2-whisker;
2. $\lambda$ is symmetric;
3. its bilinear Christoffel extensions $\Gamma(x;-,-)$ are symmetric.
These are equivalent torsion criteria; none is a curvature/flatness criterion.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Intrinsic torsion of an affine connection](definitions/intrinsic-affine-torsion.md) — `af_2d700b712a3fcfb5cb0aef66`
- [Symmetric affine connections](definitions/symmetric-affine-connection.md) — `af_ee390c807eb2a6e39fe64985`
- [The chartwise Christoffel defect](definitions/christoffel-defect.md) — `af_1c57db4144953032a5d406ec`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Affine connections preserve the adjacent neighbour relations](supporting-results/affine-neighbour-preservation.md) — `af_a02a8a10575125f7fc957fb6`
- [Unique bilinear extension of the Christoffel defect](supporting-results/christoffel-bilinear-extension.md) — `af_6f294824fb49e6cfd1147b5e`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, Proposition 2.3.1 and (2.3.11)–(2.3.13). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
