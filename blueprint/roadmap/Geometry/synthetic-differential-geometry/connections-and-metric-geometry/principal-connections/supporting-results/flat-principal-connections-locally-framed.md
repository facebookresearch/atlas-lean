# Flat principal connections locally come from framings under exactness

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Suppose $P,M$ are manifolds, $P\to M$ locally admits sections, and the
local exactness principle holds for closed $G$-valued one-forms on the base.
Every flat principal connection locally is $A^k$ for a principal framing $k$.
In the backward-transport presentation this means
$$A(x,y)v=k(x)\delta(k(y),v).$$
A local section $h$ pulls the closed connection form back; a local primitive
$g$ of that form gives $k=h\,g^{-1}$. No global framing is asserted.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Principal connections and connection forms](../principal-connection.md) — `af_d7ee030f6aa9bcc21f2ce6a0`
- [Flat bundle connections](../../bundle-connections-and-curvature/definitions/flat-bundle-connection.md) — `af_2e0448400fe49ec0e16dd175`
- [Local sections of a principal bundle](../definitions/local-principal-sections.md) — `af_1c06aaee8f73c7b0e1a0a75a`
- [Local exactness principle for group-valued one-forms](../../affine-connections/definitions/local-group-exactness.md) — `af_c52611cba730dc27510b08b6`
- [Principal transport induced by a framing](../definitions/principal-connection-from-framing.md) — `af_199bbf97b3aee494d619c416`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Flat principal connections](../flat-principal-connections.md) — `af_5446ef0da101f8d9d0267028`
- [Pullback preserves closed group-valued one-forms](group-one-form-pullback-closed.md) — `af_fc4a0a5a2561ed464b62a72f`
- [A principal connection-form map is a normalized group-valued one-form](connection-form-laws.md) — `af_7bd8703e5bafb17024e2d79f`
- [Properties of the neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.7, Proposition 5.7.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
