# Conservation of the energy function of a time-independent Lagrangian

**Theorem.** Along every solution of the Euler–Lagrange equations of a $C^2$ Lagrangian, the energy function $h = \dot q \cdot \partial_{\dot q} L - L$ changes at the rate $dh/dt = -\partial_t L$. Then $h$ is conserved whenever $L$ does not depend explicitly on time, the conservation law that Noether's theorem attaches to time translations.

Setting. $I \subset \mathbb{R}$ is an open interval, $U \subset \mathbb{R}^n$ open, $L : I \times U \times \mathbb{R}^n \to \mathbb{R}$ of class $C^2$, and a solution is a $C^2$ curve $q : I \to U$ satisfying $\frac{d}{dt}\partial_v L(t, q, \dot q) = \partial_q L(t, q, \dot q)$, the same conventions as [Noether's theorem for point symmetries](noether-point-symmetry-charge.md). Define $h(t, q, v) = v \cdot \partial_v L(t, q, v) - L(t, q, v)$.

1. For every solution $q$, $\frac{d}{dt} h(t, q(t), \dot q(t)) = -\partial_t L(t, q(t), \dot q(t))$.
2. If $\partial_t L = 0$ identically, $h$ is constant along every solution.
3. For a natural Lagrangian $L = \tfrac12 \dot q^{\mathsf T} G(q)\, \dot q - V(q)$ with $G(q)$ symmetric, $h = \tfrac12 \dot q^{\mathsf T} G(q) \dot q + V(q)$, kinetic plus potential energy.

## Depends on

None.

## Proof depends on

None.

## Expansion

By the chain rule, $\frac{d}{dt} L = \partial_t L + \partial_q L \cdot \dot q + \partial_v L \cdot \ddot q$, while $\frac{d}{dt}(\dot q \cdot \partial_v L) = \ddot q \cdot \partial_v L + \dot q \cdot \frac{d}{dt}\partial_v L = \ddot q \cdot \partial_v L + \dot q \cdot \partial_q L$ on solutions; subtracting gives part 1. Part 3 uses Euler's identity $v \cdot \partial_v(\tfrac12 v^{\mathsf T} G v) = v^{\mathsf T} G v$. A time translation $t \mapsto t + s$ moves time, not configurations, so it is not a vector field $\xi$ on $U$ as in the point-symmetry page; it becomes one after adding $t$ as a configuration coordinate with a parametrized action, and its Noether charge is then $-h$. The direct proof above avoids that reformulation. At the revision Atlas pins, Physlib proves energy conservation for two specific systems, `energy_conservation_of_equationOfMotion` for the [harmonic oscillator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean#L554) and for the [simple pendulum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean#L835); this page is the general identity for an arbitrary $C^2$ Lagrangian. Dissipative systems are not Lagrangian in this sense, so their energy loss is not a counterexample.

## Sources

- E. Noether, "Invariant variation problems", English translation by M. A. Tavel, Transport Theory and Statistical Physics 1 (1971), 186–207; arXiv:physics/0503066v3. https://doi.org/10.1080/00411457108231446
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, Chapter 4. https://doi.org/10.1007/978-1-4757-2063-1
