# Skew-symmetry of mass-rate minus twice Coriolis matrix

When the Coriolis matrix $C(q, \dot q)$ is formed from the Christoffel symbols of a $C^1$ symmetric positive-semidefinite mass matrix $M(q)$, the matrix $\dot M(q) - 2C(q, \dot q)$ is skew-symmetric for every $(q, \dot q)$, which directly implies mechanical energy conservation and passivity from joint torques to joint velocities.

Let $M : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ be $C^1$, symmetric, and positive semidefinite ($M(q) \succeq 0$), let $V : \mathbb{R}^n \to \mathbb{R}$ be $C^1$, and define $\dot M(q, \dot q)$ and the Christoffel Coriolis matrix $C(q, \dot q)$ entrywise by

$$
\dot M_{ij}(q, \dot q) = \sum_{k=1}^n \frac{\partial M_{ij}}{\partial q_k}(q)\dot q_k, \qquad C_{ij}(q, \dot q) = \frac{1}{2}\sum_{k=1}^n \left(\frac{\partial M_{ij}}{\partial q_k} + \frac{\partial M_{ik}}{\partial q_j} - \frac{\partial M_{jk}}{\partial q_i}\right)\dot q_k.
$$

1. **Skew-symmetry.** The matrix $N(q, \dot q) = \dot M(q, \dot q) - 2C(q, \dot q)$ is skew-symmetric ($N^\top = -N$) for every $(q, \dot q) \in \mathbb{R}^n \times \mathbb{R}^n$:

    $$
    \big(\dot M(q, \dot q) - 2C(q, \dot q)\big)^\top = -\big(\dot M(q, \dot q) - 2C(q, \dot q)\big),
    $$

    so $w^\top (\dot M - 2C) w = 0$ for every vector $w \in \mathbb{R}^n$.

2. **Mechanical energy balance and passivity.** Along every $C^2$ solution of $M(q)\ddot q + C(q, \dot q)\dot q + \nabla V(q) = \tau$, the total mechanical energy $E(q, \dot q) = \frac{1}{2}\dot q^\top M(q)\dot q + V(q)$ satisfies $\frac{d}{dt}E(q(t), \dot q(t)) = \dot q(t)^\top \tau(t)$. In particular, whenever $V$ is bounded below (since $M(q) \succeq 0$ guarantees $\frac{1}{2}\dot q^\top M(q)\dot q \ge 0$), the input–output map $\tau \mapsto \dot q$ is passive with nonnegative storage function $S(q, \dot q) = E(q, \dot q) - \inf V \ge 0$.

**Proof.** Subtracting $2C_{ij}$ from $\dot M_{ij}$ cancels $\frac{\partial M_{ij}}{\partial q_k}\dot q_k$ identically, leaving

$$
N_{ij} = \sum_{k=1}^n \left(\frac{\partial M_{jk}}{\partial q_i} - \frac{\partial M_{ik}}{\partial q_j}\right)\dot q_k.
$$

Swapping $i$ and $j$ negates the summand term by term (without even needing symmetry of $M$), proving $N_{ji} = -N_{ij}$ and hence $w^\top N w = 0$ for all $w \in \mathbb{R}^n$. For part 2, differentiating $E$ using symmetry of $M(q)$ and substituting $M\ddot q = \tau - C\dot q - \nabla V$ gives

$$
\dot E = \dot q^\top M(q)\ddot q + \frac{1}{2}\dot q^\top \dot M(q)\dot q + \dot q^\top \nabla V(q) = \dot q^\top \tau + \frac{1}{2}\dot q^\top(\dot M - 2C)\dot q = \dot q^\top \tau.
$$

Since $M(q) \succeq 0$, both $\frac{1}{2}\dot q^\top M(q)\dot q \ge 0$ and $V(q) - \inf V \ge 0$, so $S(q, \dot q) \ge 0$ everywhere, proving passivity.

## Depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)

## Proof depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.1.3, Proposition 8.1 (skew-symmetry of $\dot M - 2C$).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.3.2, Lemma 4.2, p. 171.
