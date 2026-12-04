# Laplacian (isotropic) neighbours

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Let $(M,g)$ be a pseudo-Riemannian manifold of dimension $n\geq1$.
Define $z\sim_Lx$ chartwise by $z\sim_2x$ and
$$\chi(z)-\chi(x)\in D_L(V,G_\chi(x;-,-)).$$
Here $G_\chi$ is the constructed tangent pairing in chart principal-part
coordinates. The chart-independence theorem supplies the intrinsic relation;
put $M_L(x)=\{z:z\sim_Lx\}$.
This definition does not choose a Levi-Civita connection or impose positivity
or the extra D_L KL property. Its logarithmic description and symmetry are
separate results.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Pseudo-Riemannian metrics](pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`
- [The bilinear D_L construction](definitions/laplacian-infinitesimal-space.md) — `af_efbe1a484c230139ce8f2301`
- [The tangent pairing of a quadratic differential form](definitions/quadratic-tangent-pairing.md) — `af_66fc0e70fc46a4b86ca78684`
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md) — `af_dc92adaa07dd3433fde5ea25`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The chartwise Laplacian-neighbour condition is intrinsic](supporting-results/laplacian-neighbour-chart-independence.md) — `af_6a48049b9be4bb2d4f20efdc`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.3, L-neighbours and the equivalent chart condition, Proposition 8.3.9.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
