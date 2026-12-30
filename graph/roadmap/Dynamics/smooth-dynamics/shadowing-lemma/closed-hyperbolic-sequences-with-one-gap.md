# Closed hyperbolic sequences of maps with one gap

Let $0 < \rho < 1$ and $\rho_1 = \frac{1 + \rho}{2}$. Let $N \ge 1$, and let the indices $i$ run over $\mathbb Z / N$, represented by $0, 1, \dots, N - 1$. For each $i$ let $S_i$ and $U_i$ be finite-dimensional real normed spaces, let $A_i : S_i \to S_{i+1}$ be linear with $\| A_i \| \le \rho$, and let $B_i : U_i \to U_{i+1}$ be linear and invertible with $\| B_i^{-1} \| \le \rho$. Let $Z_i = S_i \oplus U_i \oplus \mathbb R$ with the norm $|(a, b, s)| = \max(|a|, |b|, |s|)$, and let $L_i : Z_i \to Z_{i+1}$ be the map $(a, b, s) \mapsto (A_i a, B_i b, s)$. Let $w_i$ be the [weights of the closed linear system](weighted-solutions-of-a-closed-hyperbolic-linear-system.md), $w_i = \max(\rho_1^{\,i}, \rho_1^{\,N-i})$ for $0 \le i < N$.

Let $r > 0$, and for each $i$ let $F_i$ be a map from the closed ball of radius $r$ in $Z_i$ to $Z_{i+1}$ such that $F_i - L_i$ has a Lipschitz constant of at most $\frac{1 - \rho}{4}$. Suppose that $F_i(0) = 0$ for $i \ne N - 1$ and $|F_{N-1}(0)| \le \frac{1 - \rho}{8} \, r$. Then there are $z_i = (a_i, b_i, s_i) \in Z_i$ with

$$
F_i(z_i) = (a_{i+1}, b_{i+1}, 0) \quad \text{and} \quad |z_i| \le \frac{8}{1 - \rho} \, |F_{N-1}(0)| \, w_i \qquad \text{for all } i .
$$

The constants do not depend on $N$. So an error in one place of a long closed sequence is corrected by changes whose sum is bounded by a multiple of the error.

## Depends on

- [Weighted solutions of a closed hyperbolic linear system](weighted-solutions-of-a-closed-hyperbolic-linear-system.md), for the maps $L_i$ and the weights $w_i$

## Proof depends on

- [Weighted solutions of a closed hyperbolic linear system](weighted-solutions-of-a-closed-hyperbolic-linear-system.md), for the inverse of the linear part
- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- Finite-dimensional real normed spaces are complete, and a closed subset of a complete space is complete (`FiniteDimensional.complete` and `IsClosed.isComplete` in Mathlib).

## Expansion

Compare the statement with the published shadowing and closing lemmas in the works cited below.

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Section 18.1, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187): background, for shadowing and closing in hyperbolic systems.
- R. Bowen, *ω-limit sets for Axiom A diffeomorphisms*, Journal of Differential Equations 18 (1975), no. 2, 333–339, [DOI: 10.1016/0022-0396(75)90065-0](https://doi.org/10.1016/0022-0396(75)90065-0): background, for shadowing.
- The statement with weights and its proof are derived here.
