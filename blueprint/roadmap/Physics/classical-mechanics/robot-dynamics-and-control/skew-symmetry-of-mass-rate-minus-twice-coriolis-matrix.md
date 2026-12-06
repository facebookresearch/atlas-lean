# Skew-symmetry of mass-rate minus twice Coriolis matrix

When the Coriolis matrix $C(q, \dot q)$ is formed from the Christoffel symbols of a $C^1$ symmetric positive-semidefinite mass matrix $M(q)$, the matrix $\dot M(q) - 2C(q, \dot q)$ is skew-symmetric for every $(q, \dot q)$.

Let $M : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ be $C^1$, symmetric, and positive semidefinite ($M(q) \succeq 0$), and define $\dot M(q, \dot q)$ and the Christoffel Coriolis matrix $C(q, \dot q)$ entrywise by

$$
\dot M_{ij}(q, \dot q) = \sum_{k=1}^n \frac{\partial M_{ij}}{\partial q_k}(q)\dot q_k, \qquad C_{ij}(q, \dot q) = \frac{1}{2}\sum_{k=1}^n \left(\frac{\partial M_{ij}}{\partial q_k} + \frac{\partial M_{ik}}{\partial q_j} - \frac{\partial M_{jk}}{\partial q_i}\right)\dot q_k.
$$

The matrix $N(q, \dot q) = \dot M(q, \dot q) - 2C(q, \dot q)$ is skew-symmetric ($N^\top = -N$) for every $(q, \dot q) \in \mathbb{R}^n \times \mathbb{R}^n$:

    $$
    \big(\dot M(q, \dot q) - 2C(q, \dot q)\big)^\top = -\big(\dot M(q, \dot q) - 2C(q, \dot q)\big),
    $$

    so $w^\top (\dot M - 2C) w = 0$ for every vector $w \in \mathbb{R}^n$.

**Proof.** Subtracting $2C_{ij}$ from $\dot M_{ij}$ cancels $\frac{\partial M_{ij}}{\partial q_k}\dot q_k$ identically, leaving

$$
N_{ij} = \sum_{k=1}^n \left(\frac{\partial M_{jk}}{\partial q_i} - \frac{\partial M_{ik}}{\partial q_j}\right)\dot q_k.
$$

Swapping $i$ and $j$ negates the summand term by term (without even needing symmetry of $M$), proving $N_{ji} = -N_{ij}$ and hence $w^\top N w = 0$ for all $w \in \mathbb{R}^n$.

## Depends on

- [First-kind Christoffel symbols of a mass matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel.md)
- [Christoffel correction matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-matrix.md)
- [Rate of change of a mass matrix along a velocity](../../../Analysis/control-theory/mechanical-systems-and-passivity/mass-matrix-rate.md)
- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)

## Proof depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Power cancellation for the Christoffel correction](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-cancellation-dot-product-eq.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.1.2, Proposition 8.1 (skew-symmetry of $\dot M - 2C$).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.3.2, Lemma 4.2, p. 171.
