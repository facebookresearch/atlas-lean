# Lovász–Schrijver matrix lift-and-project operators

The Lovász–Schrijver lift-and-project operators $N$ and $N_+$ lift a homogenized $0/1$ polytope cone into symmetric $(n+1) \times (n+1)$ matrices whose columns lie in the cone (with $N_+$ additionally requiring positive semidefiniteness) and project onto the diagonal.

Let $n \ge 1$ and let $P \subseteq [0, 1]^n$ be a compact convex set (in particular a polytope). Define its homogenization cone $K(P) \subseteq \mathbb{R}_{\ge 0}^{n+1}$ (indexed by $0, 1, \dots, n$) as the closure of $\{ (\lambda, \lambda x) : \lambda > 0,\; x \in P \}$, so that $x \in P$ if and only if $(1, x) \in K(P)$.

1. Let $M(K)$ be the set of all symmetric matrices $Y \in \mathbb{R}^{(n+1) \times (n+1)}$ such that:
   - $Y_{00} = 1$ and $Y_{0i} = Y_{ii}$ for every $i = 1, \dots, n$ (equivalently $Y e_0 = \operatorname{diag}(Y)$),
   - for every $i = 1, \dots, n$, both columns $Y e_i$ and $Y(e_0 - e_i)$ belong to $K(P)$.
2. Let $M_+(K) = \{ Y \in M(K) : Y \succeq 0 \}$ be the subset of positive semidefinite matrices in $M(K)$.
3. The **Lovász–Schrijver linear and semidefinite lift-and-project operators** are the projections

$$
N(P) = \bigl\{ (Y_{01}, \dots, Y_{0n}) : Y \in M(K(P)) \bigr\}, \qquad N_+(P) = \bigl\{ (Y_{01}, \dots, Y_{0n}) : Y \in M_+(K(P)) \bigr\}.
$$

Iterated rounds are defined inductively by $N^0(P) = N_+^0(P) = P$, $N^{t+1}(P) = N(N^t(P))$, and $N_+^{t+1}(P) = N_+(N_+^t(P))$.

## Depends on

- [Extended formulations and extension complexity](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/extended-formulations-and-extension-complexity/extended-formulation.md)
- [Lovász-Schrijver proof systems LS and LS+](../../../Logic/proof-theory/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/lovasz-schrijver-proof-systems.md)

## Proof depends on

None.

## Sources

- L. Lovász and A. Schrijver, "Cones of matrices and set-functions and 0-1 optimization", *SIAM Journal on Optimization* 1(2) (1991), 166–190, §1, <https://doi.org/10.1137/0801013>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 10, <https://doi.org/10.1007/978-3-319-11008-0>
