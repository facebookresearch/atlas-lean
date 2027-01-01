# Benign nonconvexity of the Burer-Monteiro factorization of smooth SDPs

For smooth semidefinite programs with $m$ constraints, every second-order critical point of the rank-$p$ Burer–Monteiro factorization is globally optimal for almost every cost once $p(p+1)/2 > m$.

**Theorem (benign landscape of the Burer–Monteiro factorization).** Consider the semidefinite program

$$
\min_{X \in \mathbb{S}^{n}} \langle C, X \rangle \quad \text{subject to} \quad \mathcal{A}(X) = b, \; X \succeq 0,
$$

with a linear map $\mathcal{A} : \mathbb{S}^n \to \mathbb{R}^m$, and its factorization over $Y \in \mathbb{R}^{n \times p}$,

$$
\min_{Y \in \mathcal{M}_p} \langle C, Y Y^\top \rangle, \qquad \mathcal{M}_p = \{ Y \in \mathbb{R}^{n \times p} : \mathcal{A}(Y Y^\top) = b \}.
$$

Assume the feasible set of the SDP is compact and that $\mathcal{M}_p$ is a smooth embedded submanifold of $\mathbb{R}^{n \times p}$ whose constraint gradients are linearly independent at every point (as for MaxCut, orthogonal synchronization and their generalizations). If $p(p+1)/2 > m$, then for almost every cost matrix $C \in \mathbb{S}^n$ (with respect to Lebesgue measure), every second-order critical point $Y$ of the factorized problem on $\mathcal{M}_p$ is a global minimizer, and $X = Y Y^\top$ is globally optimal for the SDP.

## Expansion

A second-order critical point that is rank deficient is globally optimal, since the Lagrange multiplier certificate $S = C - \mathcal{A}^*(\lambda)$ is then positive semidefinite; the genericity part shows that for almost all $C$ every critical point has rank smaller than $p$ when $p(p+1)/2 > m$, by a dimension count on the set of costs that admit full-rank critical points with too many active constraints. Pages needed: first- and second-order optimality conditions on the constraint manifold, the dual certificate for rank-deficient points, the dimension-counting genericity argument, and the Pataki–Barvinok rank bound on SDP extreme points.

## Depends on

- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Sources

- N. Boumal, V. Voroninski and A. S. Bandeira, *The non-convex Burer-Monteiro approach works on smooth semidefinite programs*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016), 2016; numbering of arXiv:1606.04970v3, Theorem 2. <https://arxiv.org/abs/1606.04970v3>
- N. Boumal, V. Voroninski and A. S. Bandeira, *Deterministic guarantees for Burer-Monteiro factorizations of smooth semidefinite programs*, Communications on Pure and Applied Mathematics 73(3), 581-608, 2020, Theorem 1.4. <https://doi.org/10.1002/cpa.21830>
