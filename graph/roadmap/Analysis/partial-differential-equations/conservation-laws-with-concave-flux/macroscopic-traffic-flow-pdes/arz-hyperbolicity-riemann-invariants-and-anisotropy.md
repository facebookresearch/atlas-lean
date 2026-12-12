# Hyperbolicity, characteristic fields, and Riemann invariants of the ARZ system

Away from vacuum the homogeneous Aw–Rascle–Zhang system is strictly hyperbolic with eigenvalues $\lambda_1 = v - \rho\, p'(\rho) < \lambda_2 = v$; the first field is genuinely nonlinear, the second linearly degenerate, and $w = v + p(\rho)$ and $v$ are its Riemann invariants.

Let $p$ be as in the Aw–Rascle–Zhang system and assume moreover that $p(\rho) \sim \rho^\gamma$ as $\rho \to 0^+$ for some $\gamma > 0$. In the variables $U = (\rho, v)$, smooth solutions with $\rho > 0$ satisfy $\partial_t U + A(U)\, \partial_x U = 0$ with

$$
A(U) = \begin{pmatrix} v & \rho \\ 0 & v - \rho\, p'(\rho) \end{pmatrix}.
$$

At every $U = (\rho, v)$ with $\rho > 0$:

1. (**Strict hyperbolicity.**) $A(U)$ has the real eigenvalues $\lambda_1(U) = v - \rho\, p'(\rho) < \lambda_2(U) = v$; they coalesce at $\rho = 0$. In particular no characteristic speed exceeds the velocity $v$.
2. (**Characteristic fields.**) Right eigenvectors are $r_1 = (1, -p'(\rho))^\top$ and $r_2 = (1, 0)^\top$. The first field is genuinely nonlinear ($\nabla \lambda_1 \cdot r_1$ never vanishes) and the second is linearly degenerate ($\nabla \lambda_2 \cdot r_2 \equiv 0$).
3. (**Riemann invariants.**) $w = v + p(\rho)$ satisfies $\nabla w \cdot r_1 \equiv 0$ and $z = v$ satisfies $\nabla z \cdot r_2 \equiv 0$. In the conservative form, the shock curves of the first family coincide with its rarefaction curves $\{w = \text{const}\}$, and $v$ is constant across contact discontinuities of the second family.

## Depends on

- [Aw–Rascle–Zhang second-order traffic system](aw-rascle-zhang-second-order-traffic-system.md)

## Proof depends on

- [Aw–Rascle–Zhang second-order traffic system](aw-rascle-zhang-second-order-traffic-system.md)

## Sources

- [A. Aw and M. Rascle, Resurrection of "second order" models of traffic flow, *SIAM J. Appl. Math.* 60 (2000), 916–938](https://doi.org/10.1137/S0036139997332099), Section 2.1, eqs. (2.3)–(2.8), and Section 2.2 (Riemann invariants, rarefaction, contact and shock curves).
- [M. Di Francesco, S. Fagioli, and M. D. Rosini, Many particle approximation of the Aw–Rascle–Zhang second order model for vehicular traffic, *Math. Biosci. Eng.* 14 (2017), 127–141](https://doi.org/10.3934/mbe.2017009), Section 1 (the Riemann-invariant coordinates $(v, w)$).
