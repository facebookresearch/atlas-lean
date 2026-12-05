# Positive definiteness of the manipulator mass matrix

For an $n$-joint rigid serial open chain where each link $i$ has symmetric positive-definite spatial inertia $\mathcal{G}_i \succ 0$ and nonzero joint screw axis $\mathcal{A}_i \ne 0$, the mass matrix $M(q) = \sum_{i=1}^n J_{b,i}(q)^\top \mathcal{G}_i J_{b,i}(q)$ is symmetric positive definite at every $q \in \mathbb{R}^n$, with uniform positive spectral bounds whenever all joints are revolute.

Let an $n$-joint rigid serial open chain have link spatial inertia matrices $\mathcal{G}_i \succ 0$ ($i = 1, \dots, n$) and serial link body Jacobians $J_{b,i}(q) \in \mathbb{R}^{6 \times n}$ whose $i$-th column equals the nonzero body-frame joint screw axis $\mathcal{A}_i \in \mathbb{R}^6 \setminus \{0\}$ and whose columns $j > i$ vanish identically (link $i$ does not depend on downstream joints $q_{i+1}, \dots, q_n$).

1. **Global symmetry and positive definiteness.** For every $q \in \mathbb{R}^n$, $M(q) = \sum_{i=1}^n J_{b,i}(q)^\top \mathcal{G}_i J_{b,i}(q)$ is symmetric and strictly positive definite ($M(q) \succ 0$), hence invertible for every configuration $q$ (even at kinematic singularities of the end-effector Jacobian).
2. **Uniform spectral bounds for all-revolute chains.** If every joint is revolute (so $q \mapsto M(q)$ is continuous and $2\pi$-periodic in every coordinate, hence factors through the compact $n$-torus $\mathbb{T}^n$), there exist constants $0 < m_{\min} \le m_{\max} < \infty$ such that

    $$
    m_{\min} I_n \preceq M(q) \preceq m_{\max} I_n \qquad \text{for all } q \in \mathbb{R}^n.
    $$

**Proof.** Symmetry follows from $\mathcal{G}_i^\top = \mathcal{G}_i$. For any $\dot q \in \mathbb{R}^n$,

$$
\dot q^\top M(q)\dot q = \sum_{i=1}^n \big(J_{b,i}(q)\dot q\big)^\top \mathcal{G}_i \big(J_{b,i}(q)\dot q\big) \ge 0.
$$

If $\dot q^\top M(q)\dot q = 0$, then $\mathcal{G}_i \succ 0$ forces $J_{b,i}(q)\dot q = 0$ for every $i = 1, \dots, n$. Proceeding by induction on $i$: for $i = 1$, $J_{b,1}(q)\dot q = \mathcal{A}_1 \dot q_1 = 0$ with $\mathcal{A}_1 \ne 0$ gives $\dot q_1 = 0$; once $\dot q_1 = \dots = \dot q_{k-1} = 0$, $J_{b,k}(q)\dot q = \mathcal{A}_k \dot q_k = 0$ with $\mathcal{A}_k \ne 0$ forces $\dot q_k = 0$. Hence $\dot q = 0$, proving $M(q) \succ 0$. For part 2, the minimum and maximum eigenvalues $\lambda_{\min}(M(q)) > 0$ and $\lambda_{\max}(M(q))$ are continuous functions on the compact torus $\mathbb{T}^n$, so they attain strictly positive minimum $m_{\min}$ and finite maximum $m_{\max}$.

## Depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)

## Proof depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.3.2, Lemma 4.2 (structural properties of the robot equations of motion), p. 171.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.1.3 (manipulator mass matrix).
