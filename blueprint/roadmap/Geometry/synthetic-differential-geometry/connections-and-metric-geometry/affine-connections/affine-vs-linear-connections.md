# Affine connections are linear connections in the tangent bundle

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Affine connections on $M$ correspond bijectively to linear bundle
connections in $TM\to M$. For an affine connection the tangent transport is

$$
(\overline P_{yx}\tau)(d)=\lambda(x,y,\tau(d)).
$$

Conversely, using the first-order log–exp bijection, a linear transport gives

$$
\lambda(x,y,z)=\exp_y(\overline P_{yx}(\log_x z)).
$$

These constructions are inverse; transports preserve the $R$-module structure
of the tangent fibres. No torsion-free or flatness hypothesis is imposed.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Bundle connections](../bundle-connections-and-curvature/bundle-connection.md) — `af_de29a0e5116d69ca74ccd2ce`
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`

## Proof depends on

- [Homogeneity forces a map of modules to be linear](../../microlinearity-and-tangent-bundles/directional-derivatives/homogeneity-forces-linearity.md) — `af_f7e92cc0edd022ca8d9d1f1e`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §4.3, Theorems 4.3.2 and 4.3.4, Proposition 4.3.7. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
