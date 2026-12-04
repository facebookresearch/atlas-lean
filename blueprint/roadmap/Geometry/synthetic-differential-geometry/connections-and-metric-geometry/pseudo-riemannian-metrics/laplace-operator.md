# The Laplace operator

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $(M,g)$ be a Riemannian $n$-manifold ($n\geq1$) over a Pythagorean
ring, and assume the KL axiom for $D_L(n)$. Let $\rho_x$ be second-order
reflection for the Levi-Civita connection of $g$. For each fixed $x$, every
$f:M_L(x)\to R$ has a unique scalar $L_f(x)$ such that

$$
f(z)+f(\rho_xz)-2f(x)=L_f(x)g(x,z)\qquad(z\sim_Lx).
$$

For a global $f:M\to R$, apply this to its restriction at each $x$.
The **Laplace operator with standard trace normalization** is
$\Delta f(x)=nL_f(x)$. Thus the right-hand side above is
$\Delta f(x)g(x,z)/n$, not $\Delta f(x)g(x,z)$.
In geodesic orthonormal coordinates this gives
$\Delta f(x)=\sum_i\partial_i^2f(x)$; it depends only on $f|_{M_L(x)}$.
The factor $n$ is the published journal convention; for
$f=\sum_i x_i^2$ in the flat metric it gives $\Delta f=2n$.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Laplacian (isotropic) neighbours](laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [Geometry of symmetric affine connections](geometry-of-symmetric-connections.md) — `af_8bb69a3a37b1b8701eacf708`
- [The Levi-Civita theorem](levi-civita-theorem.md) — `af_315bfe0cc416f9ebfef7aee7`

## Proof depends on

- [Gram–Schmidt over the number line](gram-schmidt-over-the-line.md) — `af_8eaf50102834885e910ce8b0`

## Sources

- A. Kock, “Infinitesimal aspects of the Laplace operator”, *Theory and Applications of Categories*
  9(1) (2001), 1–16, Proposition 2.3 and Theorem 2.4 (trace normalization). [Published
  text](https://mat.ub.edu/EMIS/journals/TAC/volumes/9/n1/n1.pdf).
