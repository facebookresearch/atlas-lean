# Weighted solutions of a closed hyperbolic linear system

Let $0 < \rho < 1$ and $\rho_1 = \frac{1 + \rho}{2}$. Let $N \ge 1$, and let the indices $i$ run over $\mathbb Z / N$, represented by $0, 1, \dots, N - 1$. For each $i$ let $S_i$ and $U_i$ be finite-dimensional real normed spaces, let $A_i : S_i \to S_{i+1}$ be linear with $\| A_i \| \le \rho$, and let $B_i : U_i \to U_{i+1}$ be linear and invertible with $\| B_i^{-1} \| \le \rho$. Let $Z_i = S_i \oplus U_i \oplus \mathbb R$ with the norm $|(a, b, s)| = \max(|a|, |b|, |s|)$, and let $L_i : Z_i \to Z_{i+1}$ be the map $(a, b, s) \mapsto (A_i a, B_i b, s)$. Put

$$
w_i = \max \bigl( \rho_1^{\,i}, \ \rho_1^{\,N - i} \bigr), \qquad 0 \le i < N .
$$

1. The weights satisfy $0 < w_i \le 1$, $w_0 = 1$, $w_{N-1} \ge \rho_1$, $w_{i+1} \le w_i/\rho_1$ and $w_i \le w_{i+1}/\rho_1$ for all $i$, indices taken modulo $N$, and $\sum_i w_i \le \frac{4}{1 - \rho}$.
2. For all $c_i \in Z_{i+1}$ there is exactly one family of elements $z_i = (a_i, b_i, s_i) \in Z_i$ with $L_i z_i - (a_{i+1}, b_{i+1}, 0) = c_i$ for all $i$, and

    $$
    \max_i \frac{|z_i|}{w_i} \le \frac{2}{1 - \rho} \, \max_i \frac{|c_i|}{w_i} .
    $$

The weights decrease away from the gap between the indices $N - 1$ and $0$, and the constants do not depend on $N$.

## Depends on

None.

## Proof depends on

- A geometric series with ratio in $[0,1)$ converges, and so does a series whose terms are bounded in norm by the terms of a convergent series, in a complete normed space (`summable_geometric_of_lt_one` and `Summable.of_norm_bounded` in Mathlib).
- Finite-dimensional real normed spaces are complete (`FiniteDimensional.complete` in Mathlib).

## Expansion

Compare the statement with the linear correction in a published proof of the shadowing lemma, for instance in the first book cited below.

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Section 18.1, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187): background, for shadowing and closing in hyperbolic systems.
- R. Bowen, *ω-limit sets for Axiom A diffeomorphisms*, Journal of Differential Equations 18 (1975), no. 2, 333–339, [DOI: 10.1016/0022-0396(75)90065-0](https://doi.org/10.1016/0022-0396(75)90065-0): background, for shadowing.
- The weighted statement and its proof are derived here.
