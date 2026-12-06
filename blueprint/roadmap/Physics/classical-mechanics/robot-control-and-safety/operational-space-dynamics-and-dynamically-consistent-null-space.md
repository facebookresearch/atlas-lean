# Operational-space dynamics and dynamically consistent null-space projection

For a redundant manipulator ($n \ge m$) with mass matrix $M(q) \succ 0$ and full-row-rank task Jacobian $J(q) \in \mathbb{R}^{m \times n}$, the operational-space inertia $\Lambda(q) = (J M^{-1} J^\top)^{-1}$ defines the dynamically consistent generalized inverse $\bar J = M^{-1} J^\top \Lambda$ and null-space projector $N^\top = I_n - J^\top \bar J^\top$ whose torques induce zero task-space acceleration.

Let $M(q) \in \mathbb{R}^{n \times n}$ be symmetric positive definite, let $x = \phi(q) \in \mathbb{R}^m$ ($m \le n$) be a $C^2$ task coordinate with full-row-rank Jacobian $J(q) = D\phi(q) \in \mathbb{R}^{m \times n}$, and consider manipulator dynamics $M(q)\ddot q + h(q, \dot q) = \tau$. Define the **operational-space inertia matrix**, **dynamically consistent generalized inverse**, and **null-space torque projector** by

$$
\Lambda(q) = \big(J(q) M(q)^{-1} J(q)^\top\big)^{-1}, \qquad \bar J(q) = M(q)^{-1} J(q)^\top \Lambda(q), \qquad N(q)^\top = I_n - J(q)^\top \bar J(q)^\top.
$$

Then:

1. **Positive definiteness and generalized inverse.** $\Lambda(q) \in \mathbb{R}^{m \times m}$ is symmetric positive definite, and $\bar J(q)$ is a right inverse of $J(q)$ ($J(q)\bar J(q) = I_m$) that uniquely minimizes the kinetic-energy quadratic form $\dot q^\top M(q)\dot q$ over all $\dot q$ satisfying $J(q)\dot q = \dot x$.

2. **Operational-space equation of motion.** Under the task-force plus null-space torque decomposition $\tau = J(q)^\top F + N(q)^\top \tau_0$ ($F \in \mathbb{R}^m$, $\tau_0 \in \mathbb{R}^n$), the task acceleration $\ddot x = J\ddot q + \dot J\dot q$ satisfies

    $$
    \Lambda(q)\ddot x + \bar J(q)^\top h(q, \dot q) - \Lambda(q)\dot J(q)\dot q = F,
    $$

    completely independent of $\tau_0$.

3. **Dynamic consistency, idempotence, and uniqueness.** $J(q) M(q)^{-1} N(q)^\top = 0$ and $(N(q)^\top)^2 = N(q)^\top$: any secondary torque $N(q)^\top \tau_0$ produces zero operational-space acceleration. Moreover, among all null-space torque projectors of the form $I_n - J^\top (J^\#)^\top$ (for any matrix $J^\# \in \mathbb{R}^{n \times m}$), the decoupling identity $J M^{-1}(I_n - J^\top (J^\#)^\top) = 0$ holds if and only if $J^\# = \bar J$.

**Proof.** Because $M^{-1} \succ 0$ and $\operatorname{rank} J = m$, $J M^{-1} J^\top \succ 0$ is invertible with $\Lambda = (J M^{-1} J^\top)^{-1} \succ 0$. Direct multiplication gives $J \bar J = J M^{-1} J^\top \Lambda = I_m$, and for any $\dot q$ with $J\dot q = \dot x$ we have

$$
(\bar J \dot x)^\top M (\dot q - \bar J\dot x) = \dot x^\top \Lambda J (\dot q - \bar J\dot x) = 0,
$$

proving kinetic-energy optimality. Next,

$$
J M^{-1} N^\top = J M^{-1} - J M^{-1} J^\top \Lambda J M^{-1} = J M^{-1} - I_m J M^{-1} = 0,
$$

and $(N^\top)^2 = N^\top - J^\top \Lambda (J M^{-1} N^\top) = N^\top$. For uniqueness, $J M^{-1}(I_n - J^\top (J^\#)^\top) = 0$ rearranges to $(J M^{-1} J^\top)(J^\#)^\top = J M^{-1}$; left-multiplying by $\Lambda = (J M^{-1} J^\top)^{-1}$ forces $(J^\#)^\top = \Lambda J M^{-1} = \bar J^\top$, i.e., $J^\# = \bar J$. Finally, multiplying $M\ddot q + h = J^\top F + N^\top \tau_0$ on the left by $\Lambda J M^{-1} = \bar J^\top$ annihilates $N^\top \tau_0$, turns $\Lambda J M^{-1} J^\top F$ into $F$, and converts $\Lambda J \ddot q$ into $\Lambda(\ddot x - \dot J\dot q)$, yielding part 2.

## Depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Proof depends on

- [The forward dynamics of a robot as a control-affine state-space system](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Background

- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md): kinematic manipulator Jacobians on $\mathrm{SE}(3)$.

## Sources

- O. Khatib, *A Unified Approach for Motion and Force Control of Robot Manipulators: The Operational Space Formulation*, IEEE Journal on Robotics and Automation 3(1) (1987), 43–53, [doi:10.1109/JRA.1987.1087068](https://doi.org/10.1109/JRA.1987.1087068), operational-space formulation and dynamically consistent generalized inverse.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 8 (Motion Control), Operational space control.
