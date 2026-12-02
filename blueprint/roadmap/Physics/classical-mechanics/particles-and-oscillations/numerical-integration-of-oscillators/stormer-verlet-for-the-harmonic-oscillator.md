# Störmer–Verlet integration of the harmonic oscillator

For $\ddot q = -\omega^2 q$, the Störmer–Verlet step conserves the quadratic form $v^2 + \omega^2(1 - h^2\omega^2/4)q^2$ exactly, keeps every orbit bounded if and only if $h\omega < 2$, and then keeps the oscillator energy within a fixed factor of its initial value.

Let $\omega > 0$ and step $h > 0$. The Störmer–Verlet (velocity Verlet) step for the [harmonic oscillator](../harmonic-oscillators-equilibrium-and-spring-netw/oscillator-energy.md) $\ddot q = -\omega^2q$ maps $(q_n, v_n)$ to

$$
v_{n+1/2} = v_n - \tfrac{h}{2}\omega^2 q_n, \qquad q_{n+1} = q_n + h\,v_{n+1/2}, \qquad v_{n+1} = v_{n+1/2} - \tfrac{h}{2}\omega^2 q_{n+1}.
$$

Let $E(q, v) = \tfrac12 v^2 + \tfrac12\omega^2 q^2$, the oscillator energy with unit mass and stiffness $\omega^2$ and $I(q, v) = v^2 + \omega^2(1 - h^2\omega^2/4)q^2$.

**Theorem.**

1. The step is the linear map with matrix $M = \begin{pmatrix} a & h \\ -hc & a \end{pmatrix}$ in $(q, v)$, where $a = 1 - h^2\omega^2/2$ and $c = \omega^2(1 - h^2\omega^2/4)$; $\det M = 1$.
2. $I(q_{n+1}, v_{n+1}) = I(q_n, v_n)$ for every step size $h > 0$.
3. All orbits are bounded if and only if $h\omega < 2$; for $h\omega = 2$ there are orbits growing linearly in $n$, and for $h\omega > 2$ orbits growing exponentially.
4. If $h\omega < 2$, then for every $n$, with $\kappa = 1 - h^2\omega^2/4 \in (0, 1)$,

$$
\kappa\,E(q_0, v_0) \le E(q_n, v_n) \le \kappa^{-1}E(q_0, v_0).
$$

So the energy error does not drift, unlike the explicit Euler step, whose matrix has determinant $1 + h^2\omega^2$.

## Depends on

- [Energy of a one-dimensional harmonic oscillator](../harmonic-oscillators-equilibrium-and-spring-netw/oscillator-energy.md)

## Proof depends on

None.

## Expansion

Composing the three substeps gives $M$, and $\det M = a^2 + h^2c = 1$. Since $h^2c = 1 - a^2$, expanding $I(Mx)$ gives back $I(x)$. The trace of $M$ is $2a$: for $|a| < 1$, that is $0 < h\omega < 2$, $c > 0$, so $I$ is positive definite and invariant, which bounds the orbit. At $h\omega = 2$, $M = \begin{pmatrix} -1 & h \\ 0 & -1 \end{pmatrix}$, a Jordan block; for $h\omega > 2$, $|a| > 1$ and $M$ has a real eigenvalue of modulus greater than $1$. For part 4, $I/2 = E - (h^2\omega^4/8)q^2$ and $\omega^2q^2 \le 2E$ give $\kappa E \le I/2 \le E$ at every step.

## Sources

- E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by the Störmer–Verlet method*, Acta Numerica 12, 399–450 (2003), [doi:10.1017/S0962492902000144](https://doi.org/10.1017/S0962492902000144); accepted version in the [Archive ouverte UNIGE](https://archive-ouverte.unige.ch/unige:12277).
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): CO61 (rocket science) and CO62 (projectile motion), first-year computing practicals on numerical integration of equations of motion.
