# A framing form is closed exactly when its connection is symmetric

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a $V$-framing $k$, the following are equivalent:
1. $\omega_k$ is closed;
2. $\lambda_k$ is symmetric;
3. $\lambda_k(x,y,z)=y-x+z$ on mutual-neighbour triples, using the
   canonical affine combination of those neighbours.
The pointwise closedness condition is $d\omega_k=0$; no primitive is assumed.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Framings of a neighbour manifold](../definitions/framing.md) — `af_bc235db143df9385e676c6b4`
- [The one-form of a framing](../definitions/framing-one-form.md) — `af_79ce580c1e224657acf5e190`
- [The affine connection induced by a framing](../definitions/framing-induced-connection.md) — `af_9f3f6d748ef64b40e0e3722d`
- [Symmetric affine connections](../definitions/symmetric-affine-connection.md) — `af_ee390c807eb2a6e39fe64985`
- [The simplicial coboundary of cochains](../../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/coboundary-of-a-form.md) — `af_5c1f4937f0c2143491a53f03`
- [Canonical affine combinations in a manifold](../definitions/canonical-manifold-affine-combination.md) — `af_57ce216238c2399b05e08f57`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Unique bilinear extension of the Christoffel defect](christoffel-bilinear-extension.md) — `af_6f294824fb49e6cfd1147b5e`
- [Torsion-free connections are symmetric](../torsion-free-connection.md) — `af_bfe2d6cc4dbc45d6e755942c`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.4, Theorem 2.4.2; §2.3, Proposition 2.3.4. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
