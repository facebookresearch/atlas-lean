# Curvature of an affine connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

On a mutual-first-neighbour triple $(x,y,z)$, curvature is the automorphism
$$C_\lambda(x,y,z)=P_{xz}\circ P_{zy}\circ P_{yx}:M_1(x)\to M_1(x).$$
The transport construction supplies each intermediate object, and inverse
transport supplies the automorphism structure. Composition is right to left in
this formula; the loop orientation is $x\to y\to z\to x$.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [First-monad transport of an affine connection](definitions/affine-transport-maps.md) — `af_9f074a2f2ebf86caf2d9c0ec`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Reverse affine transports are inverse](supporting-results/affine-transports-are-inverse.md) — `af_c0deca6ec54f9e8c3f1e43fe`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, (2.3.14); §5.2, Definition 5.2.8. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
