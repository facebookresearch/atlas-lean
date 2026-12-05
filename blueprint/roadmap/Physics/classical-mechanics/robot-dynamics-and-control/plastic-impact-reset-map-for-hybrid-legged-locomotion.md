# Plastic impact reset map for hybrid legged locomotion

At a perfectly inelastic (plastic) bilateral touchdown imposing $J_c(q)\dot q^+ = 0$ with full-row-rank contact Jacobian $J_c(q)$ and mass matrix $M(q) \succ 0$, the post-impact velocity $\dot q^+ = (I - M^{-1}J_c^\top W_c^{-1}J_c)\dot q^-$ is the $M$-orthogonal projection onto $\ker J_c$, uniquely dissipating kinetic energy $\frac{1}{2}(J_c\dot q^-)^\top W_c^{-1}(J_c\dot q^-)$.

Consider an articulated mechanical system at impact configuration $q$ with symmetric positive-definite mass matrix $M = M(q) \in \mathbb{R}^{n \times n}$, pre-impact generalized velocity $\dot q^- \in \mathbb{R}^n$, and a full-row-rank bilateral (persistent-sticking) contact Jacobian $J_c = J_c(q) \in \mathbb{R}^{m \times n}$ ($m \le n$). Assume an instantaneous impulsive contact reaction $\Lambda \in \mathbb{R}^m$ enforces the rigid plastic constraint $J_c \dot q^+ = 0$ with unchanged configuration ($q^+ = q^-$):

$$
M(\dot q^+ - \dot q^-) = J_c^\top \Lambda, \qquad J_c \dot q^+ = 0.
$$

Define the **inverse effective contact inertia (Delassus matrix)** $W_c = J_c M^{-1} J_c^\top \in \mathbb{R}^{m \times m}$. Then:

1. **Unique impulse and velocity reset map.** $W_c$ is symmetric positive definite, and the system has the unique solution

    $$
    \Lambda = -W_c^{-1} J_c \dot q^-, \qquad \dot q^+ = P_c \dot q^-, \qquad P_c = I_n - M^{-1} J_c^\top W_c^{-1} J_c.
    $$

    (For a unilateral frictional contact, this persistent-sticking reset is physically admissible precisely when the normal components of $\Lambda$ are nonnegative and tangential components lie in the friction cones.)

2. **Kinetic-energy optimality and dissipation.** $P_c$ is the orthogonal projection onto $\ker J_c$ in the kinetic-energy inner product $\langle u, v \rangle_M = u^\top M v$ (so $\dot q^+$ uniquely minimizes $\|\dot q^+ - \dot q^-\|_M$ over $\ker J_c$), and the kinetic energy change is nonpositive:

    $$
    \Delta T = \frac{1}{2}(\dot q^+)^\top M \dot q^+ - \frac{1}{2}(\dot q^-)^\top M \dot q^- = -\frac{1}{2}(J_c \dot q^-)^\top W_c^{-1} (J_c \dot q^-) \le 0,
    $$

    vanishing if and only if $J_c \dot q^- = 0$.

**Proof.** Because $M^{-1} \succ 0$ and $\operatorname{rank} J_c = m$, $W_c = J_c M^{-1} J_c^\top \succ 0$ is invertible. Multiplying $\dot q^+ = \dot q^- + M^{-1} J_c^\top \Lambda$ on the left by $J_c$ and enforcing $J_c \dot q^+ = 0$ yields $W_c \Lambda = -J_c \dot q^-$, giving part 1. Next,

$$
(\dot q^+)^\top M (\dot q^- - \dot q^+) = -(\dot q^+)^\top J_c^\top \Lambda = -(J_c \dot q^+)^\top \Lambda = 0,
$$

so $\dot q^+$ and $\dot q^- - \dot q^+$ are $M$-orthogonal, proving that $P_c$ is the $M$-orthogonal projector onto $\ker J_c$. By the $M$-Pythagorean identity, $\|\dot q^-\|_M^2 = \|\dot q^+\|_M^2 + \|\dot q^- - \dot q^+\|_M^2$, and

$$
\|\dot q^- - \dot q^+\|_M^2 = \Lambda^\top J_c M^{-1} J_c^\top \Lambda = (J_c \dot q^-)^\top W_c^{-1} (J_c \dot q^-) \ge 0,
$$

yielding the exact dissipation formula with equality iff $J_c \dot q^- = 0$.

## Depends on

- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)

## Proof depends on

- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)

## Background

- [Floating-base locomotion and zero-moment-point balance](floating-base-locomotion-dynamics-and-zero-moment-point-criterion.md): legged locomotion context for touchdown impacts.
- [Impact kinetic energy is non-increasing](../rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-energy-le.md): scalar one-dimensional Newtonian impact law.
- [Hybrid automata and their executions](../../../Analysis/control-theory/hybrid-systems/hybrid-automata-and-their-executions.md): reset maps in hybrid dynamical systems.

## Sources

- E. R. Westervelt, J. W. Grizzle, C. Chevallereau, J. H. Choi, and B. Morris, *Feedback Control of Dynamic Bipedal Robot Locomotion*, CRC Press, 2007, [doi:10.1201/9781420053739](https://doi.org/10.1201/9781420053739), rigid impact reset map for bipedal locomotion.
- B. Brogliato, *Nonsmooth Mechanics: Models, Dynamics and Control*, 3rd ed., Springer, 2016, [doi:10.1007/978-3-319-28664-8](https://doi.org/10.1007/978-3-319-28664-8), inelastic impact projection and nonsmooth mechanics.
