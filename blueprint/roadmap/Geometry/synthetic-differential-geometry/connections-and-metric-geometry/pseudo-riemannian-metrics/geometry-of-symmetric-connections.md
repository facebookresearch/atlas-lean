# Geometry of symmetric affine connections

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

A symmetric affine connection extends the first-order log–exp bijection
to inverse maps $\exp_x^{(2)}:D_2(T_xM)\to M_2(x)$ and $\log_x^{(2)}$.
With Christoffel convention $\lambda(x,y,z)=y-x+z+\Gamma(x;y-x,z-x)$,

$$
\exp_x^{(2)}(u)=x+u+\tfrac12\Gamma(x;u,u),\quad
\log_x^{(2)}(x+u)=u-\tfrac12\Gamma(x;u,u).
$$

They define reflection $\rho_x(z)=\exp_x^{(2)}(-\log_x^{(2)}z)$.
For any quadratic differential form, even a degenerate one unrelated to the
connection, $g(x,z)=\langle\log_x^{(2)}z,\log_x^{(2)}z\rangle_x$.
No metric compatibility is needed for that identity.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Torsion-free connections are symmetric](../affine-connections/torsion-free-connection.md) — `af_bfe2d6cc4dbc45d6e755942c`
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md) — `af_635db48e2555bd8f9fd45c81`
- [Pseudo-Riemannian metrics](pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.2, (8.2.2)–(8.2.4), Proposition 8.2.9. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
