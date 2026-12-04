# The tangent pairing of a quadratic differential form

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For tangents $t_1,t_2$ at $x$, define $\langle t_1,t_2\rangle_x$ as the unique
coefficient with
$$de\,\langle t_1,t_2\rangle_x=-\tfrac12 g(t_1(d),t_2(e))
  \qquad(d,e\in D).$$
The two argument points are second neighbours. Vanishing on either axis and
the KL axiom for $D\times D$ construct the coefficient. This defines the
pairing map; its bilinearity and coordinate identification are separate.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Quadratic differential forms](quadratic-differential-form.md) — `af_3813c71006994cd35e5b1a0e`
- [Tangent bundle M^D](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [The object D of first-order infinitesimals](../../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md) — `af_b38d74dccb6e5a8d6b475f62`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Properties of the neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, tangent-pairing construction preceding Proposition 8.1.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
