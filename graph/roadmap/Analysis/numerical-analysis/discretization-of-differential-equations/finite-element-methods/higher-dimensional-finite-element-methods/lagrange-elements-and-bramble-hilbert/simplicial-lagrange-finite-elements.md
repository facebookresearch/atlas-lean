# Unisolvence and H¹-conformity of simplicial Lagrange finite elements

The degree-$k$ simplicial Lagrange element in arbitrary dimension $d \ge 1$ is unisolvent on the principal lattice of a $d$-simplex and assembles into a globally continuous $H^1$-conforming finite-element space on any conforming triangulation.

Let $d \ge 1$ and $k \ge 1$, let $T \subset \mathbb{R}^d$ be a nondegenerate $d$-simplex with vertices $a_0, \dots, a_d$ and barycentric coordinates $\lambda_0, \dots, \lambda_d$, and let $\mathcal{P}_k(T)$ be the space of polynomials of total degree at most $k$ on $T$, of dimension $\binom{k + d}{d}$. Define the principal lattice nodes

$$
\mathcal{L}_k(T) = \Bigl\{ x = \sum_{j=0}^d \frac{\alpha_j}{k} a_j : \alpha \in \mathbb{N}_0^{d+1},\; \sum_{j=0}^d \alpha_j = k \Bigr\},
$$

and let $\Sigma_k(T) = \{v \mapsto v(x) : x \in \mathcal{L}_k(T)\}$. Then:

1. (**Unisolvence**) $(T, \mathcal{P}_k(T), \Sigma_k(T))$ is a Ciarlet finite element;
2. (**Face determination and $H^1$-conformity**) for every $(d-1)$-dimensional face $F$ of $T$, the restriction $v|_F$ of $v \in \mathcal{P}_k(T)$ is uniquely determined by the nodal values at $\mathcal{L}_k(T) \cap F$. Consequently, on a conforming simplicial triangulation $\mathcal{T}_h$ of a polyhedral domain $\Omega \subset \mathbb{R}^d$ (where distinct simplices intersect only in a common subsimplex or empty set), the assembled piecewise-$\mathcal{P}_k$ space $V_h = \{v_h \in C^0(\overline{\Omega}) : v_h|_T \in \mathcal{P}_k(T) \text{ for all } T \in \mathcal{T}_h\}$ satisfies $V_h \subset H^1(\Omega)$, and the subspace vanishing on $\partial\Omega$ satisfies $V_{h,0} \subset H^1_0(\Omega)$.

## Depends on

- [Ciarlet finite element triple and unisolvence](ciarlet-finite-element-and-unisolvence.md)
- [Sobolev space $H^1(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Ciarlet finite element triple and unisolvence](ciarlet-finite-element-and-unisolvence.md)
- [Sobolev space $H^1(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 3, Proposition 3.2.1 and Section 3.3, pp. 71–77.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 2, Theorem 2.2.1, pp. 46–48.
