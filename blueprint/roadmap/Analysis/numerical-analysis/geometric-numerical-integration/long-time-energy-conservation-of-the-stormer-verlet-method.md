# Long-time energy conservation of the Störmer–Verlet method

This node covers the following theorem. Let $H(p, q) = \tfrac12 p^{\mathsf T} M^{-1} p + U(q)$ with $M$ symmetric positive definite and $U$ infinitely differentiable, and let $(p_n, q_n)$ be computed by the [Störmer–Verlet method](stormer-verlet-method.md) with step $h \in (0, h_0]$, for some $h_0 > 0$. Suppose the numerical solution stays in a compact set $K \subset \mathbb{R}^{2d}$. Then for every positive integer $N$ there are constants $C$ and $C_N$, independent of $n$ and $h$ and depending on bounds of the derivatives of $H$ up to order $N + 1$ on a neighborhood of $K$, such that

$$|H(p_n, q_n) - H(p_0, q_0)| \le C h^2 + C_N h^N t \qquad \text{for } 0 \le t = nh \le h^{-N}.$$

Applying the bound with $N + 2$ in place of $N$ shows that, for every $N$, the energy error stays $O(h^2)$, without drift, for $0 \le t \le h^{-N}$. For an analytic Hamiltonian the bound refines to $C h^2 + C_0 e^{-c/h} t$ for $t \le e^{c/h}$, so the error is $O(h^2)$ for $t \le e^{c/(2h)}$.

## Expansion

A good expansion has separate pages for: the modified differential equation of a one-step method (for a method with the expansion $\Phi_h(y) = y + hf(y) + h^2 d_2(y) + \dots$, the truncated vector field $f + h f_2 + \dots + h^{N-1} f_N$ whose time-$h$ flow agrees with $\Phi_h$ up to $O(h^{N+1})$); the fact that for a symplectic method applied to a Hamiltonian system each truncated modified equation is Hamiltonian, with modified Hamiltonian $\tilde H = H + O(h^2)$ for the second-order Störmer–Verlet method; the local estimate $\tilde H(\Phi_h(y)) - \tilde H(y) = O(h^{N+1})$ on $K$; and the telescoping sum that turns it into the bound above. The exponentially small version needs analytic estimates for an optimally truncated modified equation.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

- [Symplecticity of the Störmer–Verlet method](symplecticity-of-the-stormer-verlet-method.md)

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 4.1, Theorem 4.1 (construction of the modified equation); Section 4.3, Theorem 4.3 (modified equations of symplectic methods for Hamiltonian systems are Hamiltonian); Section 5.1, Theorem 5.1 and its first proof, after Benettin and Giorgilli, with the remark on exponentially long times for analytic Hamiltonians. <https://hal.science/hal-04957214>
