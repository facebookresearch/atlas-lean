# Contact models, grasp map, and hand Jacobian

For a multi-fingered hand contacting a rigid object at $k$ points with contact models (frictionless, hard-finger, or soft-finger), the grasp map $G$ maps contact forces into object wrenches, the hand Jacobian $J_h(\theta)$ maps finger joint velocities to contact velocities, and contact kinematics obeys $J_h(\theta)\dot\theta = G^\top \mathcal{V}_o$.

Let a rigid object in $\mathbb{R}^3$ (spatial wrench $(m, f) \in \mathbb{R}^6$; analogously planar wrench $(f_x, f_y, m_z)^\top \in \mathbb{R}^3$ in $\mathbb{R}^2$) be contacted at $k$ points $c_1, \dots, c_k$ with local contact frames $\{c_i\}$ whose $z$-axes point inward normal to the object surface (inward normal $n_i$ and tangent $t_i$ in $\mathbb{R}^2$), with relative poses $T_{c_i o} \in \mathrm{SE}(3)$ between $\{c_i\}$ and the object frame $\{o\}$.

1. **Point contact models and friction cones.** Each contact $i$ transmits a local wrench $B_{c_i} f_{c_i}$ ($B_{c_i} \in \mathbb{R}^{d \times m_i}$ full column rank, $f_{c_i} \in \mathcal{FC}_i \subseteq \mathbb{R}^{m_i}$) according to its model:

    - *Frictionless point contact* ($m_i = 1$): normal force $f_{n,i} \ge 0$ along the inward normal.
    - *Point contact with friction / hard finger* ($m_i = 3$ in $\mathbb{R}^3$, $m_i = 2$ in $\mathbb{R}^2$): $\mathcal{FC}_i$ enforces $f_{n,i} \ge 0$ and $\|f_{t,i}\|_2 \le \mu_i f_{n,i}$ ($\mu_i > 0$).
    - *Soft-finger contact* ($m_i = 4$ in $\mathbb{R}^3$): adds torsional spin moment $|m_{n,i}| \le \gamma_i f_{n,i}$ ($\gamma_i > 0$).

2. **Grasp map $G$.** Writing $m_c = \sum_{i=1}^k m_i$, product cone $\mathcal{FC} = \prod_{i=1}^k \mathcal{FC}_i$ in $\mathbb{R}^{m_c}$, and single-contact map $G_i = \mathrm{Ad}_{T_{c_i o}}^\top B_{c_i}$ in $\mathbb{R}^3$ (or the planar $3 \times m_i$ map sending local force $f$ to $(f, p_i \times f)$ in $\mathbb{R}^2$), the **grasp map** $G \in \mathbb{R}^{d \times m_c}$ is

    $$
    G = \begin{bmatrix} G_1 & G_2 & \cdots & G_k \end{bmatrix}, \qquad \mathcal{F}_o = G f_c = \sum_{i=1}^k G_i f_{c_i}.
    $$

3. **Hand Jacobian and fundamental grasp constraint.** For $k$ fingers with disjoint joint vectors $\theta_i \in \mathbb{R}^{n_i}$ ($n = \sum_{i=1}^k n_i$) and fingertip body Jacobians $J_{f_i}(\theta_i) \in \mathbb{R}^{d \times n_i}$ expressed in $\{c_i\}$, the **hand Jacobian** is

    $$
    J_h(\theta) = \operatorname{blkdiag}\big(B_{c_1}^\top J_{f_1}(\theta_1),\, \dots,\, B_{c_k}^\top J_{f_k}(\theta_k)\big) \in \mathbb{R}^{m_c \times n}.
    $$

    Non-slipping persistent contact with object twist $\mathcal{V}_o \in \mathbb{R}^d$ imposes the **fundamental grasp constraint** $J_h(\theta)\dot\theta = G^\top \mathcal{V}_o$, with dual static equilibrium $\tau = J_h(\theta)^\top f_c$ and $\mathcal{F}_o = G f_c$.

## Depends on

- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)
- [Coulomb friction cone is convex](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/convex-friction-cone.md)

## Proof depends on

- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)
- [Coulomb friction cone is convex](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/convex-friction-cone.md)

## Background

- [Positive spanning sets and first-order form closure](positive-spanning-sets-and-first-order-form-closure.md): frictionless geometric form closure.

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 5, Sections 5.2.1–5.2.2 (contact models and grasp map, pp. 214–223) and Section 5.5 (grasp constraints and hand Jacobian, pp. 234–239).
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 12.1 (contact kinematics) and Section 12.2.3 (force closure).
