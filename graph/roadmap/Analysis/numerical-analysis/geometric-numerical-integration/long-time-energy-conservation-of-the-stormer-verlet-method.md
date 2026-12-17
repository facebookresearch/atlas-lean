# Long-time energy conservation of the Störmer–Verlet method

This node covers the following theorem. Let $H(p, q) = \tfrac12 p^{\mathsf T} M^{-1} p + U(q)$ with $M$ symmetric positive definite and $U$ infinitely differentiable, and let $(p_n, q_n)$ be computed by the [Störmer–Verlet method](stormer-verlet-method.md) with step $h \in (0, h_0]$, for some $h_0 > 0$. Suppose the numerical solution stays in a compact set $K \subset \mathbb{R}^{2d}$. Then for every positive integer $N$ there are constants $C$ and $C_N$, independent of $n$ and $h$ and depending on bounds of the derivatives of $H$ up to order $N + 1$ on a neighborhood of $K$, such that

$$|H(p_n, q_n) - H(p_0, q_0)| \le C h^2 + C_N h^N t \qquad \text{for } 0 \le t = nh \le h^{-N}.$$

Applying the bound with $N + 2$ in place of $N$ shows that, for every $N$, the energy error stays $O(h^2)$, without drift, for $0 \le t \le h^{-N}$. For an analytic Hamiltonian the bound refines to $C h^2 + C_0 e^{-c/h} t$ for $t \le e^{c/h}$, so the error is $O(h^2)$ for $t \le e^{c/(2h)}$.

## Expansion

For the smooth estimate, apply the Hamiltonian modified-equation theorem on $\mathbb R^{2d}$ using the symplecticity of the Störmer–Verlet step. In momentum and position coordinates $y=(p,q)$, expanding the two momentum half-steps and the position step gives the coefficient of $h^2$ as $\tfrac12(-\nabla^2 U(q)M^{-1}p,-M^{-1}\nabla U(q))$. This is the exact-flow coefficient $\tfrac12 DF(y)F(y)$ for $F(p,q)=(-\nabla U(q),M^{-1}p)$, so $H_2$ can be chosen to be zero. The one-step defect and telescoping bounds then give the smooth energy estimate.

For the analytic case, justify a truncation order proportional to $1/h$ that gives a uniform one-step flow error of order $h e^{-c/h}$ on $K$. At that truncation order, establish both $O(h^2)$ closeness of the modified Hamiltonian to $H$ and uniform first-derivative bounds on a neighborhood of $K$. These estimates are needed to telescope the exponentially small energy defects and obtain $C h^2+C_0 e^{-c/h}t$ for $0\le t\le e^{c/h}$, and hence $O(h^2)$ for $0\le t\le e^{c/(2h)}$.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on


- [Symplecticity of the Störmer–Verlet method](symplecticity-of-the-stormer-verlet-method.md)
- [Truncated modified equation of a one-step method](truncated-modified-equation.md)
- [Hamiltonian structure of truncated modified equations](hamiltonian-modified-equation.md)
- [One-step defect of the truncated modified Hamiltonian](modified-energy-one-step-defect.md)
- [Energy error from telescoping one-step defects](telescoping-modified-energy.md)

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 4.1, Theorem 4.1 (construction of the modified equation); Section 4.3, Theorem 4.3 (modified equations of symplectic methods for Hamiltonian systems are Hamiltonian); Section 5.1, Theorem 5.1 and its first proof, after Benettin and Giorgilli, with the remark on exponentially long times for analytic Hamiltonians. <https://hal.science/hal-04957214>
