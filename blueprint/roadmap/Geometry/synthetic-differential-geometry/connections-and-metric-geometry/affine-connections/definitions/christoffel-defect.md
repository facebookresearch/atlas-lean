# The chartwise Christoffel defect

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Let $M$ be a formally open subobject of a finite-free $R$-module $V$, with an
affine connection $\lambda$. Its Christoffel defect is the map
$\gamma_\lambda:M\times D(V)\times D(V)\to V$ defined by
$$\gamma_\lambda(x;d,e)=\lambda(x,x+d,x+e)-x-d-e.$$
This defines the defect on infinitesimal arguments only; bilinear extension to
$V\times V$ is a separate result.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](../affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Infinitesimal spaces of a finite-dimensional vector space](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, (2.3.12) and its defining paragraph. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
