# Equivalence of recursive Newton–Euler and Euler–Lagrange dynamics

For any $n$-link rigid open chain under gravitational potential $V(q) = -\sum_{k=1}^n m_k g_0^\top p_{c_k}(q)$ with an external end-effector wrench $\mathcal{F}_{\mathrm{tip}}$, the joint torque vector $\tau_{\mathrm{RNEA}}$ produced by the Recursive Newton–Euler Algorithm equals the Euler–Lagrange torque $M(q)\ddot q + C(q, \dot q)\dot q + g(q)$ plus $J_{b, n+1}^\top \mathcal{F}_{\mathrm{tip}}$ identically.

Let an $n$-link rigid serial open chain have the same link frames $\{i\}$, home poses $M_{i-1,i}$, screw axes $\mathcal{A}_i$, spatial inertias $\mathcal{G}_i \succ 0$, and pure gravitational potential energy $V(q) = -\sum_{k=1}^n m_k g_0^\top p_{c_k}(q)$ in both the Euler–Lagrange and RNEA formulations, with $T_{n+1, n} = M_{n, n+1}^{-1}$ and end-effector body Jacobian $J_{b, n+1}(q) \in \mathbb{R}^{6 \times n}$. Then for every $(q, \dot q, \ddot q) \in (\mathbb{R}^n)^3$ and every tip wrench $\mathcal{F}_{\mathrm{tip}} \in \mathbb{R}^6$,

$$
\tau_{\mathrm{RNEA}}(q, \dot q, \ddot q, \mathcal{F}_{\mathrm{tip}}) = M(q)\ddot q + C(q, \dot q)\dot q + g(q) + J_{b, n+1}(q)^\top \mathcal{F}_{\mathrm{tip}}.
$$

**Proof.** Writing the net rigid-body link wrench

$$
\mathcal{F}_i^{\mathrm{net}} = \mathcal{G}_i \dot{\mathcal{V}}_i - [\mathrm{ad}_{\mathcal{V}_i}]^\top \mathcal{G}_i \mathcal{V}_i,
$$

and unrolling the backward recursion from $i = n$ down to $i = 1$ via composition of adjoint maps gives

$$
\tau_i = \mathcal{A}_i^\top \mathcal{F}_i = \sum_{k=i}^n \big(\mathrm{Ad}_{T_{k, i}} \mathcal{A}_i\big)^\top \mathcal{F}_k^{\mathrm{net}} + \big(\mathrm{Ad}_{T_{n+1, i}} \mathcal{A}_i\big)^\top \mathcal{F}_{\mathrm{tip}}.
$$

Notice that $\mathrm{Ad}_{T_{k, i}} \mathcal{A}_i$ is precisely the $i$-th column of link $k$'s body Jacobian $J_{b, k}(q)$ (for $i \le k$, and $0$ for $i > k$), while $\dot{\mathcal{V}}_i$ shifts $\frac{d}{dt}\mathcal{V}_i$ by $-\mathrm{Ad}_{T_{i, 0}}(0, g_0)$ for each link's inertial acceleration by the body-frame gravity acceleration. Thus for any virtual velocity $\delta\dot q \in \mathbb{R}^n$, with $\delta \mathcal{V}_k = J_{b, k}(q)\delta\dot q$,

$$
\delta\dot q^\top \tau_{\mathrm{RNEA}} = \sum_{k=1}^n \delta\mathcal{V}_k^\top \Big(\mathcal{G}_k \frac{d}{dt}\mathcal{V}_k - [\mathrm{ad}_{\mathcal{V}_k}]^\top \mathcal{G}_k \mathcal{V}_k - \mathcal{G}_k \mathrm{Ad}_{T_{k, 0}}(0, g_0)\Big) + \delta\mathcal{V}_{n+1}^\top \mathcal{F}_{\mathrm{tip}}.
$$

By d'Alembert's principle of virtual work on the total Lagrangian $L = T - V$, the sum over $k$ equals the virtual work of $M(q)\ddot q + C(q, \dot q)\dot q + g(q)$, while the tip term equals $\delta\dot q^\top J_{b, n+1}(q)^\top \mathcal{F}_{\mathrm{tip}}$. Since $\delta\dot q \in \mathbb{R}^n$ is arbitrary, the two torque vectors are identical.

## Depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Recursive Newton–Euler algorithm for inverse dynamics](recursive-newton-euler-algorithm-for-inverse-dynamics.md)

## Proof depends on

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Recursive Newton–Euler algorithm for inverse dynamics](recursive-newton-euler-algorithm-for-inverse-dynamics.md)
- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Sections 8.3–8.4 (Newton–Euler inverse dynamics and closed-form equations).
- R. Featherstone, *Rigid Body Dynamics Algorithms*, Springer, 2008, [doi:10.1007/978-1-4899-7560-7](https://doi.org/10.1007/978-1-4899-7560-7), equivalence of Newton–Euler and Lagrangian manipulator equations.
