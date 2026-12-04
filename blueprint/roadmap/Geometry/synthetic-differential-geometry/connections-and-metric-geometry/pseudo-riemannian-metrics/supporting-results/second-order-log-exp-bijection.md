# Second-order log–exp bijections for symmetric affine connections

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For each symmetric affine connection and point $x$, there is a unique
parameter-uniform inverse pair extending the first-order log–exp maps,
$$E_x:D_2(T_xM)\longleftrightarrow M_2(x):L_x,$$
characterized in a chart by
$$E_x(u)=x+u+\tfrac12\Gamma(x;u,u),\qquad
  L_x(x+u)=u-\tfrac12\Gamma(x;u,u).$$
The signs use $\lambda(x,y,z)=y-x+z+\Gamma(x;y-x,z-x)$.
The construction factors the symmetric map
$\lambda(x,\exp_xv_1,\exp_xv_2)$ through addition of first-order vectors.
It is only a second-order bijection, not an exponential on all of $TM$.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Symmetric affine connections](../../affine-connections/definitions/symmetric-affine-connection.md) — `af_ee390c807eb2a6e39fe64985`
- [Tangent bundle M^D](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [The logarithm of a neighbour](../../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/logarithm-of-a-neighbour.md) — `af_721d1ae83b1d5a1863b7ff9f`
- [Infinitesimal spaces of a finite-dimensional vector space](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Unique bilinear extension of the Christoffel defect](../../affine-connections/supporting-results/christoffel-bilinear-extension.md) — `af_6f294824fb49e6cfd1147b5e`
- [The log–exp bijection between first neighbours and tangent vectors](../../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md) — `af_d82614c44961c00ceab2a890`
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md) — `af_dd6c2a86a6bdaff5aa34ce25`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.2, extending log–exp, (8.2.1)–(8.2.3). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
