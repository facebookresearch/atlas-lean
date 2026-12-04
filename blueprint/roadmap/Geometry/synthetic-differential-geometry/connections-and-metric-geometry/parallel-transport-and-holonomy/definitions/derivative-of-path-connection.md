# The derivative of a path connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a path connection, define its infinitesimal connection by
$$\sigma'(x,y)=\sigma([x,y])\qquad(x\sim y).$$
Here $[x,y]:R\to M$ is the canonical affine path of two first neighbours.
The constant and reversal laws give the identity and inverse-symmetry laws
of the resulting groupoid connection. This is a construction, not a recovery theorem.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Path connections in an internal groupoid](path-connection.md) — `af_b9363d7206a73fb9955a2707`
- [Canonical affine combinations in a manifold](../../affine-connections/definitions/canonical-manifold-affine-combination.md) — `af_57ce216238c2399b05e08f57`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

None.

## Expansion

Link these exact notion/result providers when present:

- Connections in a groupoid — `af_c77893550e3c294dac6424cd` (statement provider).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, differentiation before Example 5.8.8. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
