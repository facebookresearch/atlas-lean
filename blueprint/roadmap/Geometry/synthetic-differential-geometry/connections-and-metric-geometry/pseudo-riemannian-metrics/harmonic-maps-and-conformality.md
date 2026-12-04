# Harmonic functions and conformal maps

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Work with Riemannian manifolds over a Pythagorean ring and assume the
KL axiom for $D_L(n)$. A scalar function $f:M\to R$ is **harmonic at $x$**
when $\Delta f(x)=0$. Equivalently,

$$
f(x)=\tfrac12(f(z)+f(\rho_xz))\qquad\text{for every }z\sim_Lx,
$$

where $\rho_x$ is reflection for the Levi-Civita connection.

For manifolds of the same positive dimension, a diffeomorphism
$h:M\to M'$ is conformal if and only if it preserves the Laplacian-neighbour
relation in both directions. Conformal means that there is a positive
invertible scalar function $\Lambda:M\to R$ with

$$
g'(h(x),h(z))=\Lambda(x)g(x,z)\qquad(x\sim_2z).
$$

This result concerns diffeomorphisms and harmonic scalar functions, not all
harmonic maps between arbitrary manifolds. It is unchanged by the nonzero
factor $n$ in the published trace normalization of $\Delta$.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The Laplace operator](laplace-operator.md) — `af_7b1f8440b1d09b8746c0472e`
- [Laplacian (isotropic) neighbours](laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [Pseudo-Riemannian metrics](pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.4, the harmonicity definition preceding Theorem 8.4.5 and Theorems
  8.4.5–8.4.6. [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in
  the August 2009 author draft; numbering to verify against print.
