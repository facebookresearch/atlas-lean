# Recursive Newton–Euler algorithm for inverse dynamics

The Recursive Newton–Euler Algorithm (RNEA) computes the required joint torques $\tau \in \mathbb{R}^n$ of an $n$-link open chain in $O(n)$ operations by a forward pass propagating link twists and accelerations from base to tip followed by a backward pass propagating spatial wrenches from tip to base.

Consider an $n$-link serial open chain with base frame $\{0\}$, link frames $\{1\}, \dots, \{n\}$, end-effector frame $\{n+1\}$, home relative poses $M_{i-1, i} \in \mathrm{SE}(3)$, joint screw axes $\mathcal{A}_i \in \mathbb{R}^6$ expressed in link frame $\{i\}$, spatial inertias $\mathcal{G}_i \succ 0$, gravity vector $g_0 \in \mathbb{R}^3$, external tip wrench $\mathcal{F}_{n+1} = \mathcal{F}_{\mathrm{tip}} \in \mathbb{R}^6$ expressed in $\{n+1\}$, and relative transforms

$$
T_{i, i-1}(q_i) = e^{-[\mathcal{A}_i] q_i} M_{i-1, i}^{-1} \quad (1 \le i \le n), \qquad T_{n+1, n} = M_{n, n+1}^{-1}.
$$

Given $(q, \dot q, \ddot q) \in (\mathbb{R}^n)^3$, the **Recursive Newton–Euler Algorithm (RNEA)** computes $\tau = (\tau_1, \dots, \tau_n)$ in two $O(n)$ sweeps:

1. **Initialization (base).** Set $\mathcal{V}_0 = 0$ and $\dot{\mathcal{V}}_0 = (0, -g_0) \in \mathbb{R}^6$ (incorporating gravity as an upward base acceleration).
2. **Forward recursion ($i = 1, \dots, n$).** Propagate each link's body twist and spatial acceleration:

    $$
    \mathcal{V}_i = \mathrm{Ad}_{T_{i, i-1}}\mathcal{V}_{i-1} + \mathcal{A}_i \dot q_i,
    $$

    $$
    \dot{\mathcal{V}}_i = \mathrm{Ad}_{T_{i, i-1}}\dot{\mathcal{V}}_{i-1} + [\mathrm{ad}_{\mathcal{V}_i}]\mathcal{A}_i \dot q_i + \mathcal{A}_i \ddot q_i.
    $$

3. **Backward recursion ($i = n, \dots, 1$).** Propagate spatial wrenches transmitted across joint $i$ and project onto joint axis $\mathcal{A}_i$:

    $$
    \mathcal{F}_i = \mathrm{Ad}_{T_{i+1, i}}^\top \mathcal{F}_{i+1} + \mathcal{G}_i \dot{\mathcal{V}}_i - [\mathrm{ad}_{\mathcal{V}_i}]^\top \mathcal{G}_i \mathcal{V}_i, \qquad \tau_i = \mathcal{F}_i^\top \mathcal{A}_i.
    $$

## Depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [The exponential of a screw motion and the product-of-exponentials formula](../robot-kinematics/the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Proof depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Sections 8.3.1–8.3.2 (Newton–Euler inverse dynamics algorithm).
- R. Featherstone, *Rigid Body Dynamics Algorithms*, Springer, 2008, [doi:10.1007/978-1-4899-7560-7](https://doi.org/10.1007/978-1-4899-7560-7), recursive Newton–Euler algorithm.
