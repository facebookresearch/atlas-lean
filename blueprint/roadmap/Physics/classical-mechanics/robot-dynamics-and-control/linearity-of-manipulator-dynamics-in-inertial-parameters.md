# Linearity of manipulator dynamics in inertial parameters

When each link's mass, first mass moment $m_i c_i$, and six independent entries of its origin-frame inertia tensor $\mathcal{I}_{o,i}$ are collected into a $10n$-dimensional inertial parameter vector $\pi$, the open-chain manipulator dynamics depend linearly on $\pi$: $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = Y(q, \dot q, \ddot q)\pi$.

For each link $i \in \{1, \dots, n\}$ of a rigid open chain with smooth forward kinematics, let $m_i > 0$ be its mass, $c_i \in \mathbb{R}^3$ its center of mass in link frame $\{i\}$, $h_i = m_i c_i \in \mathbb{R}^3$ its first mass moment, and $\mathcal{I}_{o,i} = \mathcal{I}_{c,i} - m_i [c_i]^2$ its symmetric $3 \times 3$ inertia tensor about the origin of $\{i\}$. Stack the ten scalar parameters of link $i$ into $\pi_i \in \mathbb{R}^{10}$,

$$
\pi_i = (m_i,\, h_{i,x},\, h_{i,y},\, h_{i,z},\, I_{xx,i},\, I_{xy,i},\, I_{xz,i},\, I_{yy,i},\, I_{yz,i},\, I_{zz,i}),
$$

and form $\pi = (\pi_1, \dots, \pi_n) \in \mathbb{R}^{10n}$.

1. **Linearity of spatial inertia and Lagrangian.** Each link's spatial inertia matrix $\mathcal{G}_{o,i}$ in frame $\{i\}$,

    $$
    \mathcal{G}_{o,i} = \begin{bmatrix} \mathcal{I}_{o,i} & m_i [c_i] \\ -m_i [c_i] & m_i I_3 \end{bmatrix} = \begin{bmatrix} \mathcal{I}_{o,i} & [h_i] \\ -[h_i] & m_i I_3 \end{bmatrix},
    $$

    and gravitational potential energy $V_i(q) = -g_0^\top (m_i p_i(q) + R_i(q) h_i)$ are linear functions of $\pi_i$ (where $(R_i(q), p_i(q)) \in \mathrm{SE}(3)$ is the pose of link frame $\{i\}$ in the world frame and $g_0 \in \mathbb{R}^3$ is the gravity vector).

2. **Dynamic regressor representation.** There exists a smooth kinematic **regressor matrix** $Y(q, \dot q, \ddot q) \in \mathbb{R}^{n \times 10n}$, depending solely on link geometry and $(q, \dot q, \ddot q)$ (and $g_0$), such that

    $$
    M(q)\ddot q + C(q, \dot q)\dot q + g(q) = Y(q, \dot q, \ddot q)\,\pi \qquad \text{for all } q, \dot q, \ddot q \in \mathbb{R}^n.
    $$

**Proof.** Every entry of $\mathcal{G}_{o,i}$ is either $0$ or $\pm 1$ times a single coordinate of $\pi_i$, so link kinetic energy $T_i = \frac{1}{2}\mathcal{V}_i^\top \mathcal{G}_{o,i}\mathcal{V}_i$ is linear in $\pi_i$. Similarly, $V_i(q) = -g_0^\top (m_i p_i(q) + R_i(q) h_i)$ is linear in $(m_i, h_i)$. Summing over $i = 1, \dots, n$, the total Lagrangian $L(q, \dot q; \pi)$ is linear in $\pi$ with smooth kinematic coefficients. Because the Euler–Lagrange operator $\frac{d}{dt}\partial_{\dot q} - \partial_q$ is linear in $L$ and $\pi$ is constant in time, applying it to $L$ yields an expression linear in $\pi$ whose $n \times 10n$ coefficient matrix defines $Y(q, \dot q, \ddot q)$.

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)

## Sources

- C. G. Atkeson, C. H. An, and J. M. Hollerbach, *Estimation of Inertial Parameters of Manipulator Loads and Links*, International Journal of Robotics Research 5(3) (1986), 101–119, [doi:10.1177/027836498600500306](https://doi.org/10.1177/027836498600500306), linearity of manipulator dynamics in inertial parameters.
- J.-J. E. Slotine and W. Li, *On the Adaptive Control of Robot Manipulators*, International Journal of Robotics Research 6(3) (1987), 49–59, [doi:10.1177/027836498700600303](https://doi.org/10.1177/027836498700600303), linear parameterization of robot dynamics.
