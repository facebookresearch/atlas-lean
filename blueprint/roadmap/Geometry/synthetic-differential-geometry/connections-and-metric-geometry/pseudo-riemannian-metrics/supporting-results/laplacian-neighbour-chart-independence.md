# The chartwise Laplacian-neighbour condition is intrinsic

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a pseudo-Riemannian metric and $x\sim_2z$, the chart condition
$$\chi(z)-\chi(x)\in D_L(V,G_\chi(x;-,-))$$
is independent of the chart around $x$. The tensor $G_\chi$ is the tangent
pairing transported by the chart's principal-part identification.
A transition is its tangent linear isometry plus a quadratic correction on
the second monad. Neither positive definiteness nor a chosen Levi-Civita
connection is needed for this chart-independence result.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Pseudo-Riemannian metrics](../pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`
- [The bilinear D_L construction](../definitions/laplacian-infinitesimal-space.md) — `af_efbe1a484c230139ce8f2301`
- [The tangent pairing of a quadratic differential form](../definitions/quadratic-tangent-pairing.md) — `af_66fc0e70fc46a4b86ca78684`
- [The neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md) — `af_dc92adaa07dd3433fde5ea25`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The tangent pairing is the symmetric bilinear coordinate tensor](quadratic-tangent-pairing-is-bilinear.md) — `af_9d442cc41d06df11047e815a`
- [Scaled bilinear isomorphisms preserve D_L](scaled-isomorphisms-preserve-d-l.md) — `af_a980c1ea609a1b6a091178f4`
- [Quadratic corrections do not change D_L membership](quadratic-corrections-preserve-d-l.md) — `af_f9297c091ab55e8bedab5162`
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md) — `af_dd6c2a86a6bdaff5aa34ce25`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.3, Proposition 8.3.1 and the coordinate condition in Proposition 8.3.9.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
