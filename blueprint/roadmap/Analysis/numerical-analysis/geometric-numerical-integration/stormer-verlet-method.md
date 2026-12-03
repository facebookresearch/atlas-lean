# Störmer–Verlet method

Let $f : \mathbb{R}^d \to \mathbb{R}^d$ and consider the second-order system $\ddot q = f(q)$, written as $\dot q = v$, $\dot v = f(q)$. For a step $h \in \mathbb{R}$, the *Störmer–Verlet method* is the one-step map $\Phi_h : (q_n, v_n) \mapsto (q_{n+1}, v_{n+1})$ of $\mathbb{R}^d \times \mathbb{R}^d$ given by

$$v_{n+1/2} = v_n + \tfrac{h}{2} f(q_n), \qquad q_{n+1} = q_n + h\, v_{n+1/2}, \qquad v_{n+1} = v_{n+1/2} + \tfrac{h}{2} f(q_{n+1}).$$

It is explicit. Its positions satisfy the two-step recurrence $q_{n+1} - 2q_n + q_{n-1} = h^2 f(q_n)$ for $n \ge 1$, and concatenating the last half-step of one step with the first of the next gives the staggered form $v_{n+1/2} = v_{n-1/2} + h f(q_n)$, $q_{n+1} = q_n + h v_{n+1/2}$, known as the leapfrog method.

For a Hamiltonian $H(p, q) = \tfrac12 p^{\mathsf T} M^{-1} p + U(q)$ with a symmetric positive definite mass matrix $M$ and potential $U$, the momenta $p = Mv$ and $f = -M^{-1} \nabla U$ turn the method into

$$p_{n+1/2} = p_n - \tfrac{h}{2} \nabla U(q_n), \qquad q_{n+1} = q_n + h M^{-1} p_{n+1/2}, \qquad p_{n+1} = p_{n+1/2} - \tfrac{h}{2} \nabla U(q_{n+1}),$$

the composition of a half kick, a drift and a half kick.

## Depends on

## Proof depends on

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 1.1, the two-step formulation (1.2); Section 1.2, the one-step formulation (1.5), variant (A), and the staggered form (1.7); Section 1.3 on the names Störmer, Verlet and leapfrog; Section 2.2, the Hamiltonian (2.8) and the reduction of (2.10) to (1.5) with $p_n = M v_n$. <https://hal.science/hal-04957214>
