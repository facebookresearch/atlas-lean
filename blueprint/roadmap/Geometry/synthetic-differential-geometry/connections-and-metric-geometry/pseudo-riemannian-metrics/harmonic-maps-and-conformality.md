# Conformal diffeomorphisms preserve Laplacian neighbours

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Let $h:M\to M'$ be an invertible morphism between Riemannian manifolds of
the same dimension $n\geq1$, and assume the specific D_L(n) KL property.
Then $h$ is conformal if and only if
$$z\sim_Lx\ \Longleftrightarrow\ h(z)\sim_Lh(x).$$
Both directions and invertibility are essential. In second-order log–exp
coordinates the induced map and its tangent linear isomorphism agree to
first order; the quadratic-correction result compares their D_L membership.
The linear criterion then gives the positive scale. This is not a theorem
about arbitrary harmonic maps or noninvertible maps between different dimensions.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Conformal diffeomorphisms of Riemannian manifolds](definitions/conformal-diffeomorphism.md) — `af_523146159bce07d0c64baae6`
- [Riemannian metrics](definitions/riemannian-metric.md) — `af_f74f085cd0699add2acfa218`
- [Laplacian (isotropic) neighbours](laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [The specific KL property for D_L(n)](definitions/d-l-kock-lawvere-property.md) — `af_7a61c05d009c8eabd7a17953`
- [Positive invertible scalars](definitions/positive-scalar.md) — `af_2a9d23176d650f7f1995ceb0`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The D_L preservation criterion for conformal linear isomorphisms](supporting-results/conformal-linear-d-l-criterion.md) — `af_ac0558b78f3c133cab27f304`
- [Quadratic corrections do not change D_L membership](supporting-results/quadratic-corrections-preserve-d-l.md) — `af_f9297c091ab55e8bedab5162`
- [Any symmetric-connection logarithm describes Laplacian neighbours](supporting-results/laplacian-neighbours-log-description.md) — `af_9b9f588d47e049e0b7ca9d1c`
- [Second-order log–exp bijections for symmetric affine connections](supporting-results/second-order-log-exp-bijection.md) — `af_b8590f33bd4e7ab3a4e0a540`
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`
- [Properties of the neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`
- [The tangent pairing is the symmetric bilinear coordinate tensor](supporting-results/quadratic-tangent-pairing-is-bilinear.md) — `af_9d442cc41d06df11047e815a`
- [The coordinate tensor of a quadratic differential form](supporting-results/quadratic-form-coordinate-tensor.md) — `af_5ad3f86049295d48e85e0733`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.4, Theorem 8.4.6, using Propositions 8.3.7 and 8.3.1. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
