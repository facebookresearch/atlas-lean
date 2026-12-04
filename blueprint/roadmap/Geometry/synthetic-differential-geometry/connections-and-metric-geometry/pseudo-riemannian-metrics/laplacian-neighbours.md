# Laplacian (isotropic) neighbours

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $(M,g)$ be a pseudo-Riemannian manifold of dimension $n\geq1$.
For a finite-free tangent fibre $V$ with its nondegenerate symmetric pairing,
put, when $n\geq2$,

$$
D_L(V)=\{a\in V:\langle a,a\rangle\langle u,v\rangle
=n\langle a,u\rangle\langle a,v\rangle\text{ for all }u,v\in V\}.
$$

For $n=1$ put $D_L(V)=D_2(V)$. Using the second-order logarithm for the
Levi-Civita connection, define

$$
z\sim_L x\quad\Longleftrightarrow\quad z\sim_2x\ \land\
\log_x^{(2)}z\in D_L(T_xM).
$$

This relation is reflexive and symmetric, and
$M_1(x)\subseteq M_L(x)\subseteq M_2(x)$. In a chart it can equivalently
be tested by $z-x\in D_L(V)$ for the pairing $G(x;-,-)$; the quadratic
correction in $\log_x^{(2)}$ does not change this condition.

For a positive-definite metric over a Pythagorean ring, orthonormal
coordinates identify $D_L(V)$ with

$$
D_L(n)=\{a:a_i a_j=0\ (i\ne j),\ a_i^2=a_j^2\}.
$$

For $n=1$, this notation also includes $a^3=0$. The specific KL axiom
used in Laplacian and conformal geometry says that a function
$D_L(n)\to R$ vanishing on $D(n)$ is a unique multiple of $\sum_i a_i^2$.
Positive definiteness and that additional KL instance are not part of the
bare bilinear definition of $D_L(V)$.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Pseudo-Riemannian metrics](pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`
- [Geometry of symmetric affine connections](geometry-of-symmetric-connections.md) — `af_8bb69a3a37b1b8701eacf708`
- [The Levi-Civita theorem](levi-civita-theorem.md) — `af_315bfe0cc416f9ebfef7aee7`

## Proof depends on

- [Gram–Schmidt over the number line](gram-schmidt-over-the-line.md) — `af_8eaf50102834885e910ce8b0`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.3, (8.3.1), Propositions 8.3.1–8.3.2, 8.3.8–8.3.9 and the KL axiom.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
