# Riemann solution and invariant region for the Aw–Rascle–Zhang system

For Riemann data with positive left density in the invariant region $\mathcal{R}$, the homogeneous Aw–Rascle–Zhang system has a unique self-similar weak solution whose 1-shocks satisfy the Lax entropy condition: a 1-wave followed by a 2-contact discontinuity, with values in $\mathcal{R}$.

Let $v_m > 0$ and let $p \in C^0([0, \infty)) \cap C^2((0, \infty))$ be increasing, with $p(\rho) \sim \rho^\gamma$ as $\rho \to 0^+$ for some $\gamma > 0$, $\rho\, p''(\rho) + 2 p'(\rho) > 0$ for $\rho > 0$, and $\lim_{\rho \to \infty} p(\rho) > v_m$. Write $w(\rho, v) = v + p(\rho)$ and $\lambda_1, \lambda_2$ for the eigenvalues of the ARZ system, and let

$$
\mathcal{R} = \bigl\{(\rho, v) \in \mathbb{R}^2 : \rho \ge 0,\ 0 \le v \le v_m,\ v + p(\rho) \le v_m\bigr\}.
$$

A discontinuity of the first family with speed $s$, left state $U_-$ and right state $U_+$, is a **Lax 1-shock** if $s < \lambda_1(U_-)$ and $\lambda_1(U_+) < s < \lambda_2(U_+)$.

Let $U_L = (\rho_L, v_L)$ and $U_R = (\rho_R, v_R)$ lie in $\mathcal{R}$ with $\rho_L > 0$, and set $w_L = v_L + p(\rho_L)$. The Riemann problem for the conservative ARZ system in $(\rho, y)$ with these data has a unique self-similar weak solution whose discontinuities of the first family are Lax 1-shocks. It takes values in $\mathcal{R}$ for all $t > 0$ (the velocity is not determined where $\rho = 0$), and it consists of a 1-wave from $U_L$ to an intermediate state followed by a 2-contact discontinuity of speed $v_R$:

1. (**Braking.**) If $\rho_R > 0$ and $v_R \le v_L$: a Lax 1-shock from $U_L$ to $U_M = (\rho_M, v_R)$, where $p(\rho_M) = w_L - v_R$, then a 2-contact from $U_M$ to $U_R$.
2. (**Accelerating.**) If $\rho_R > 0$ and $v_L \le v_R \le w_L$: a centered 1-rarefaction wave from $U_L$ to the same $U_M$, then a 2-contact from $U_M$ to $U_R$.
3. (**Vacuum in between.**) If $\rho_R > 0$ and $v_R > w_L$: a 1-rarefaction wave from $U_L$ to the vacuum state, vacuum, then a 2-contact into $U_R$ at speed $v_R$.
4. (**Vacuum on the right.**) If $\rho_R = 0$: a single 1-rarefaction wave from $U_L$ to the vacuum.

## Depends on

- [Aw–Rascle–Zhang second-order traffic system](aw-rascle-zhang-second-order-traffic-system.md)
- [Hyperbolicity, characteristic fields, and Riemann invariants of the ARZ system](arz-hyperbolicity-riemann-invariants-and-anisotropy.md)

## Proof depends on

- [Hyperbolicity, characteristic fields, and Riemann invariants of the ARZ system](arz-hyperbolicity-riemann-invariants-and-anisotropy.md)

## Sources

- [A. Aw and M. Rascle, Resurrection of "second order" models of traffic flow, *SIAM J. Appl. Math.* 60 (2000), 916–938](https://doi.org/10.1137/S0036139997332099), Section 2.2 (Lax 1-shocks, eq. (2.28)), Section 3 (Cases 1–4), Section 4 (admissibility) and Theorem 5.1.
