# Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics

A robotic system subject to $k$ linearly independent Pfaffian velocity constraints $A(q)\dot q = 0$ obeys the Lagrange–d'Alembert equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau + A(q)^\top \lambda$, with unique constraint multiplier $\lambda$ doing zero work along constrained motions, while bracket-generating constraint distributions are locally controllable by the Rashevskii–Chow theorem.

Let $M(q) \succ 0$ be $C^1$ on an open set $U \subseteq \mathbb{R}^n$, let $A : U \to \mathbb{R}^{k \times n}$ ($1 \le k < n$) be smooth ($C^\infty$) with full row rank $k$ everywhere on $U$, let $C(q, \dot q)$ be the Christoffel Coriolis matrix of $M(q)$, let $V : U \to \mathbb{R}$ be $C^1$ with $g(q) = \nabla V(q)$ and energy $E = \frac{1}{2}\dot q^\top M\dot q + V(q)$, defining the **Pfaffian velocity constraint** $A(q)\dot q = 0$ and constraint distribution $\Delta(q) = \ker A(q)$ of constant rank $n - k$.

1. **Nonholonomic reachability.** When the iterated Lie brackets of smooth vector fields spanning the smooth constraint distribution $\Delta = \ker A$ generate the entire tangent space $T_q U$ everywhere on $U$ (the bracket-generating / Lie algebra rank condition), any two configurations in the same connected component of $U$ are joined by an admissible curve satisfying $A(q(t))\dot q(t) = 0$ by the Rashevskii–Chow theorem.
2. **Lagrange–d'Alembert equation and unique multiplier.** Under ideal (workless) constraint forces $A(q)^\top \lambda$ ($\lambda \in \mathbb{R}^k$), every $C^2$ constrained motion obeys

    $$
    M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau + A(q)^\top \lambda, \qquad A(q)\dot q = 0.
    $$

    Because $A(q) M(q)^{-1} A(q)^\top \in \mathbb{R}^{k \times k}$ is symmetric positive definite, differentiating $A(q)\dot q = 0$ determines $\lambda$ uniquely as

    $$
    \lambda = -\big(A M^{-1} A^\top\big)^{-1}\Big(A M^{-1}\big(\tau - C\dot q - g\big) + \dot A\dot q\Big).
    $$

3. **Zero constraint power.** Along every constrained trajectory, $\dot q^\top A(q)^\top \lambda = (A(q)\dot q)^\top \lambda = 0$, so mechanical energy obeys $\frac{d}{dt}E = \dot q^\top \tau$ with zero power dissipated by the constraint forces.

**Proof.** For part 1, the Rashevskii–Chow connectivity theorem directly gives local reachability along $\Delta$-horizontal curves whenever $\operatorname{Lie}(\Delta) = TU$. For part 2, differentiating $A(q(t))\dot q(t) = 0$ yields $A\ddot q + \dot A\dot q = 0$. Substituting $\ddot q = M^{-1}(\tau + A^\top \lambda - C\dot q - g)$ gives

$$
\big(A M^{-1} A^\top\big)\lambda = -A M^{-1}(\tau - C\dot q - g) - \dot A\dot q.
$$

Since $M^{-1} \succ 0$ and $\operatorname{rank} A = k$, $A M^{-1} A^\top \succ 0$ is invertible, proving uniqueness of $\lambda$. Part 3 follows immediately from $\dot q^\top (A^\top \lambda) = (A\dot q)^\top \lambda = 0$ combined with $\dot M - 2C$ skew-symmetry.

## Depends on

- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Skew-symmetry of mass-rate minus twice Coriolis matrix](skew-symmetry-of-mass-rate-minus-twice-coriolis-matrix.md)
- [Rashevskii–Chow theorem on bracket-generating distributions](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/rashevskii-chow.md)

## Proof depends on

- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Skew-symmetry of mass-rate minus twice Coriolis matrix](skew-symmetry-of-mass-rate-minus-twice-coriolis-matrix.md)
- [Rashevskii–Chow theorem on bracket-generating distributions](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/rashevskii-chow.md)

## Background

- [Nonholonomic unicycle kinematics is globally controllable](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md) and [Car-like robot with steering is globally controllable](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/kinematics-turning-radius-and-controllability-of-a-car-like-robot.md): canonical robotic examples of nonholonomic Pfaffian constraints.

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 6, Section 6.1 (Lagrange's equations with constraints, pp. 265–271) and Chapter 7, Section 7.2 (controllability and Frobenius's theorem, pp. 321–329).
- A. M. Bloch, *Nonholonomic Mechanics and Control*, 2nd ed., Springer, 2015, [doi:10.1007/978-1-4939-3017-3](https://doi.org/10.1007/978-1-4939-3017-3), nonholonomic mechanics and Lagrange–d'Alembert equations.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.7 (constrained dynamics).
