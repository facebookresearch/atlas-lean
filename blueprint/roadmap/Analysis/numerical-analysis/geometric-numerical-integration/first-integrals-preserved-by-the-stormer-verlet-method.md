# First integrals preserved by the Störmer–Verlet method

Let $f : \mathbb{R}^d \to \mathbb{R}^d$, let $\Phi_h$ be the [Störmer–Verlet method](stormer-verlet-method.md) for $\dot q = v$, $\dot v = f(q)$ with any step $h$, and write $(\hat q, \hat v) = \Phi_h(q, v)$.

1. **Linear first integrals.** If $b, c \in \mathbb{R}^d$ satisfy $b^{\mathsf T} v + c^{\mathsf T} f(q) = 0$ for all $q, v$, so that $I(q, v) = b^{\mathsf T} q + c^{\mathsf T} v$ is a first integral, then $I(\hat q, \hat v) = I(q, v)$.
2. **Quadratic first integrals of mixed type.** If $C$ is a real $d \times d$ matrix and $c \in \mathbb{R}^d$ satisfy $f(q)^{\mathsf T}(Cq + c) + v^{\mathsf T} C v = 0$ for all $q, v$, so that $I(q, v) = v^{\mathsf T}(Cq + c)$ is a first integral, then $I(\hat q, \hat v) = I(q, v)$.

In part 1 the hypothesis forces $b = 0$ and $c^{\mathsf T} f = 0$, and the velocity updates preserve $c^{\mathsf T} v$. Part 2 covers the total angular momentum of an $N$-body system with central pair forces, and so all first integrals that Noether's theorem attaches to the symmetries of a Hamiltonian $\tfrac12 p^{\mathsf T}M^{-1}p + U(q)$. General quadratic first integrals are not preserved: for the harmonic oscillator $H = \tfrac12 p^2 + \tfrac12 \omega^2 q^2$ the propagation matrix is not orthogonal, and the energy oscillates.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 3, the definition (3.1) of a first integral, Theorem 3.3 and its proof (linear first integrals), Example 3.4 (the harmonic oscillator), and Theorem 3.5 and its proof (first integrals $v^{\mathsf T}(Cq + c)$), with the discussion of Noether's theorem after it. <https://hal.science/hal-04957214>
