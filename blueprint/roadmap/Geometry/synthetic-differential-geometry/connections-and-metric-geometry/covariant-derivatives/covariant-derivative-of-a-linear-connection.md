# The differential operator of a linear connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a vector field $X$ and a global section $Z$ of a module bundle with
vector-KL fibres and a linear connection, define the section $\nabla_XZ$ by
$$(\nabla_XZ)(x)=\nabla^{\mathrm{loc}}_{X(x)}(Z|_{M_1(x)}).$$
This defines the global differential operator from the covariant principal-part
construction and restriction of a section to its first jet. Leibniz identities
are separate theorems, and no global flow is used.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [The principal part of a transported section jet](definitions/covariant-principal-part.md) — `af_018d00f5ee3f496162e31819`
- [Vector field](../../microlinearity-and-tangent-bundles/vector-fields-and-infinitesimal-transformations/vector-field.md) — `af_02a18d2e3162c33771dafb0d`
- [Section one-jets of a bundle](definitions/section-one-jet.md) — `af_099fecd27615fe6c80c44b4f`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §4.6, globalization preceding Theorem 4.6.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
