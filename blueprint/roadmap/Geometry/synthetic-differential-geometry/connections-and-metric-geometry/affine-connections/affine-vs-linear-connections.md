# Affine connections are linear connections in the tangent bundle

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Affine connections on $M$ correspond bijectively to linear connections on $TM$.
The forward tangent transport is
$$(\overline P_{yx}\tau)(d)=\lambda(x,y,\tau(d)).$$
The inverse construction is
$$\lambda(x,y,z)=\exp_y(\overline P_{yx}(\log_x z)).$$
Here log and exp are the first-monad constructions. Neither symmetry nor
flatness is assumed. The comparison uses the based-one-jet/linear-map theorem.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Linear connections on internal module bundles](../bundle-connections-and-curvature/definitions/linear-bundle-connection.md) — `af_b0ba6ecee26674603e6b4a8c`
- [Vector bundles](../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md) — `af_50d8703416edff22c00a113d`
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [The logarithm of a neighbour](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/logarithm-of-a-neighbour.md) — `af_721d1ae83b1d5a1863b7ff9f`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Affine connections preserve the adjacent neighbour relations](supporting-results/affine-neighbour-preservation.md) — `af_a02a8a10575125f7fc957fb6`
- [Reverse affine transports are inverse](supporting-results/affine-transports-are-inverse.md) — `af_c0deca6ec54f9e8c3f1e43fe`
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md) — `af_d82614c44961c00ceab2a890`
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`
- [One-jets correspond to linear maps of tangent spaces](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/one-jets-and-linear-maps.md) — `af_2686f5ca374552c085da3cf9`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §4.3, Proposition 4.3.7 and Theorems 4.3.2, 4.3.4. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
