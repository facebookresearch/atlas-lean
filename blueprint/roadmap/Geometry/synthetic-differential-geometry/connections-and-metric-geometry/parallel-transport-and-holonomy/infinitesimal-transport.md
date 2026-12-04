# Infinitesimal parallel transport

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

For an affine connection and $x\sim y$, transport
$P_{yx}:M(x)\to M(y)$, $z\mapsto\lambda(x,y,z)$, is an isomorphism with inverse
$P_{xy}$. It is equivariant for the scalar action centred at the basepoint:

$$
P_{yx}((1-a)x+az)=(1-a)y+aP_{yx}(z)\qquad(a\in R).
$$

Via the first-order log–exp bijections its extension to tangent fibres is
$R$-linear. This is infinitesimal transport; no path-integration hypothesis is
needed.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](../affine-connections/affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Maps preserve affine combinations of mutual neighbours](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/affine-combinations-of-neighbours.md) — `af_0001b9d2f9700331fa6cca83`
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, Proposition 2.3.7; §4.3, Proposition 4.3.7. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
