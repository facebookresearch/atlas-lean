# Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics

A robotic system subject to $k$ linearly independent Pfaffian velocity constraints $A(q)\dot q = 0$ obeys the Lagrange–d'Alembert equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau + A(q)^\top \lambda$, with a unique constraint multiplier $\lambda$.

Let $M(q) \succ 0$ be $C^1$ on an open set $U \subseteq \mathbb{R}^n$, let $A : U \to \mathbb{R}^{k \times n}$ ($1 \le k < n$) be smooth ($C^\infty$) with full row rank $k$ everywhere on $U$, let $C(q, \dot q)$ be the Christoffel Coriolis matrix of $M(q)$, let $V : U \to \mathbb{R}$ be $C^1$ with $g(q) = \nabla V(q)$, defining the **Pfaffian velocity constraint** $A(q)\dot q = 0$ and constraint distribution $\Delta(q) = \ker A(q)$ of constant rank $n - k$.

Under ideal (workless) constraint forces $A(q)^\top \lambda$ ($\lambda \in \mathbb{R}^k$), every $C^2$ constrained motion obeys

    $$
    M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau + A(q)^\top \lambda, \qquad A(q)\dot q = 0.
    $$

    Because $A(q) M(q)^{-1} A(q)^\top \in \mathbb{R}^{k \times k}$ is symmetric positive definite, differentiating $A(q)\dot q = 0$ determines $\lambda$ uniquely as

    $$
    \lambda = -\big(A M^{-1} A^\top\big)^{-1}\Big(A M^{-1}\big(\tau - C\dot q - g\big) + \dot A\dot q\Big).
    $$

**Proof.** Differentiating $A(q(t))\dot q(t) = 0$ yields $A\ddot q + \dot A\dot q = 0$. Substituting $\ddot q = M^{-1}(\tau + A^\top \lambda - C\dot q - g)$ gives

$$
\big(A M^{-1} A^\top\big)\lambda = -A M^{-1}(\tau - C\dot q - g) - \dot A\dot q.
$$

Since $M^{-1} \succ 0$ and $\operatorname{rank} A = k$, $A M^{-1} A^\top \succ 0$ is invertible, proving uniqueness of $\lambda$.

## Depends on

- [First-kind Christoffel symbols of a mass matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel.md)
- [Christoffel correction matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-matrix.md)
- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)

## Proof depends on

- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)

## Background

- [Rashevskii–Chow theorem on bracket-generating distributions](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/rashevskii-chow.md): reachability along a bracket-generating constraint distribution.
- [Nonholonomic unicycle kinematics is globally controllable](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md) and [Car-like robot with steering is globally controllable](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/kinematics-turning-radius-and-controllability-of-a-car-like-robot.md): canonical robotic examples of nonholonomic Pfaffian constraints.

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 6, Section 6.1 (Lagrange's equations with constraints, pp. 265–271).
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.7, Equations (8.92)–(8.97) (constrained dynamics, with the multiplier's sign reversed).
