# Closed hyperbolic sequences of maps with one gap

Let $0 < \rho < 1$ and $\rho_1 = \frac{1 + \rho}{2}$. Let $N \ge 1$, and let the indices $i$ run over $\mathbb Z / N$, represented by $0, 1, \dots, N - 1$. For each $i$ let $S_i$ and $U_i$ be finite-dimensional real normed spaces, let $A_i : S_i \to S_{i+1}$ be linear with $\| A_i \| \le \rho$, and let $B_i : U_i \to U_{i+1}$ be linear and invertible with $\| B_i^{-1} \| \le \rho$. Let $Z_i = S_i \oplus U_i \oplus \mathbb R$ with the norm $|(a, b, s)| = \max(|a|, |b|, |s|)$, and let $L_i : Z_i \to Z_{i+1}$ be the map $(a, b, s) \mapsto (A_i a, B_i b, s)$. The weights

$$
w_i = \max \bigl( \rho_1^{\,i}, \ \rho_1^{\,N - i} \bigr), \qquad 0 \le i < N,
$$

decrease away from the gap between the indices $N - 1$ and $0$, and $\sum_i w_i \le \frac{4}{1 - \rho}$.

1. For all $c_i \in Z_{i+1}$ there is exactly one family of elements $z_i = (a_i, b_i, s_i) \in Z_i$ with $L_i z_i - (a_{i+1}, b_{i+1}, 0) = c_i$ for all $i$, and

    $$
    \max_i \frac{|z_i|}{w_i} \le \frac{2}{1 - \rho} \, \max_i \frac{|c_i|}{w_i} .
    $$

2. Let $r > 0$, and for each $i$ let $F_i$ be a map from the closed ball of radius $r$ in $Z_i$ to $Z_{i+1}$ such that $F_i - L_i$ has a Lipschitz constant of at most $\frac{1 - \rho}{4}$. Suppose that $F_i(0) = 0$ for $i \ne N - 1$ and $|F_{N-1}(0)| \le \frac{1 - \rho}{8} \, r$. Then there are $z_i = (a_i, b_i, s_i) \in Z_i$ with

    $$
    F_i(z_i) = (a_{i+1}, b_{i+1}, 0) \quad \text{and} \quad |z_i| \le \frac{8}{1 - \rho} \, |F_{N-1}(0)| \, w_i \qquad \text{for all } i .
    $$

The constants do not depend on $N$. So an error in one place of a long closed sequence is corrected by changes whose sum is bounded by a multiple of the error.

## Depends on

None.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A good expansion solves the linear equations by series along the sequence, and applies the contraction principle in the norm with the weights $w_i$.

## Sources

The statement and its proof are derived here.
