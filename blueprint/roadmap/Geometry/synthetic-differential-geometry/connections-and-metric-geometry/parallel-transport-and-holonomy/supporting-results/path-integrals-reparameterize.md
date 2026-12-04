# Unique path integrals are invariant under reparametrization

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

If $(\Phi,A)$ admits path integration, then for every reparametrization
$\rho:R\to R$ and path $\gamma$,
$$I_{\gamma\circ\rho}(s,t)=I_\gamma(\rho(s),\rho(t)).$$
Both sides are functors extending the same infinitesimal connection;
uniqueness of the integral gives equality.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Unique path integration of a groupoid connection](../definitions/path-integration-property.md) — `af_5fe32198731e3b570ead73f4`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Properties of the neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, (5.8.5). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
