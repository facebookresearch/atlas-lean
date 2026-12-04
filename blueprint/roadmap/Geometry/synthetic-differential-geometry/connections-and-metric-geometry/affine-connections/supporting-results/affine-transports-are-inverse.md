# Reverse affine transports are inverse

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For every $x\sim y$, the transports satisfy
$$P_{xy}\circ P_{yx}=\mathrm{id}_{M_1(x)},\qquad
P_{yx}\circ P_{xy}=\mathrm{id}_{M_1(y)}.$$
No torsion-free or flatness assumption is imposed.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [First-monad transport of an affine connection](../definitions/affine-transport-maps.md) — `af_9f074a2f2ebf86caf2d9c0ec`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`

## Proof depends on

- [Unique bilinear extension of the Christoffel defect](christoffel-bilinear-extension.md) — `af_6f294824fb49e6cfd1147b5e`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, Proposition 2.3.3 and (2.3.7). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
