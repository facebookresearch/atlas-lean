# Delassus matrix and frictionless multi-contact LCP

For an $n$-DOF mechanical system with $m$ active frictionless unilateral contacts, non-penetration complementarity reduces to a symmetric positive-semidefinite Linear Complementarity Problem $0 \le \lambda \perp W\lambda + b \ge 0$ governed by the Delassus matrix $W = J_n M^{-1} J_n^\top$, which is uniquely solvable whenever $J_n$ has full row rank.

Consider an $n$-DOF rigid mechanical system $M\ddot q + h = \tau + J_n^\top \lambda$ with symmetric positive-definite mass matrix $M \in \mathbb{R}^{n \times n}$, free acceleration $a_{\mathrm{free}} = M^{-1}(\tau - h)$, active unilateral normal-contact Jacobian $J_n \in \mathbb{R}^{m \times n}$, and normal contact forces $\lambda \in \mathbb{R}^m$. The normal contact accelerations are $a_n = J_n \ddot q + \dot J_n \dot q = W\lambda + b$, where

$$
W = J_n M^{-1} J_n^\top \in \mathbb{R}^{m \times m}, \qquad b = J_n a_{\mathrm{free}} + \dot J_n \dot q \in \mathbb{R}^m.
$$

The **frictionless unilateral contact LCP** seeks $\lambda \in \mathbb{R}^m$ satisfying

$$
\lambda \ge 0, \qquad W\lambda + b \ge 0, \qquad \lambda^\top (W\lambda + b) = 0.
$$

1. **Symmetric PSD Delassus operator and convex QP equivalence.** $W$ is symmetric positive semidefinite ($W \succeq 0$), and $\lambda \in \mathbb{R}^m$ solves the LCP if and only if $\lambda$ is a global minimizer of the convex quadratic program

    $$
    \min_{\lambda \ge 0} \; \frac{1}{2}\lambda^\top W\lambda + b^\top \lambda.
    $$

2. **Existence and uniqueness under full row rank.** If $\operatorname{rank} J_n = m$, then $W \succ 0$ is symmetric positive definite, and the LCP has a **unique** solution $\lambda^\star \in \mathbb{R}^m$ for every $b \in \mathbb{R}^m$.
3. **General (redundant-contact) solvability.** For arbitrary $J_n$ (even rank-deficient), the LCP is solvable whenever $b \in \operatorname{range}(J_n) + \mathbb{R}_{\ge 0}^m$ (in particular, whenever $\dot J_n \dot q = 0$, since $b = J_n a_{\mathrm{free}} \perp \ker W$ makes $\frac{1}{2}\lambda^\top W\lambda + b^\top\lambda$ bounded below on $\mathbb{R}_{\ge 0}^m$), and every solution yields the **same** unique generalized acceleration $\ddot q = a_{\mathrm{free}} + M^{-1} J_n^\top \lambda$.

**Proof.** Since $M^{-1} \succ 0$, $x^\top W x = \|M^{-1/2} J_n^\top x\|_2^2 \ge 0$ for all $x \in \mathbb{R}^m$, with $x^\top W x = 0$ iff $J_n^\top x = 0$; hence $W \succeq 0$ always, and $W \succ 0$ iff $\operatorname{rank} J_n = m$. Because the QP objective is convex with gradient $W\lambda + b$ on $\mathbb{R}_{\ge 0}^m$, its KKT conditions are precisely $\lambda \ge 0$, $W\lambda + b \ge 0$, $\lambda^\top (W\lambda + b) = 0$, proving part 1. When $W \succ 0$, strict convexity and coercivity guarantee a unique global minimizer $\lambda^\star$, proving part 2. In the general PSD case, any two minimizers $\lambda_1, \lambda_2$ satisfy $(\lambda_1 - \lambda_2)^\top W (\lambda_1 - \lambda_2) = 0$, hence $J_n^\top \lambda_1 = J_n^\top \lambda_2$ and identical acceleration $\ddot q$; if $b = J_n v + c$ with $c \ge 0$, completing the square yields

$$
\frac{1}{2}\lambda^\top W\lambda + b^\top \lambda = \frac{1}{2}\big\|M^{-1/2} J_n^\top \lambda + M^{1/2} v\big\|_2^2 - \frac{1}{2} v^\top M v + c^\top \lambda \ge -\frac{1}{2} v^\top M v,
$$

so Frank–Wolfe quadratic minimization guarantees existence.

## Depends on

- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Unilateral contact complementarity](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/contact-displacement-complementarity.md)

## Proof depends on

- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Unilateral contact complementarity](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/contact-displacement-complementarity.md)
- [Karush–Kuhn–Tucker conditions for convex optimization](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Background

- [Non-convexity of the unilateral complementarity set](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/not-convex-complementarity.md): why complementarity is non-convex as a constraint set even when the symmetric PSD LCP reduces to a convex QP.

## Sources

- D. E. Stewart, *Dynamics with Inequalities: Impacts and Hard Constraints*, SIAM, 2011, [doi:10.1137/1.9781611970715](https://doi.org/10.1137/1.9781611970715), frictionless multi-contact linear complementarity problems.
- R. W. Cottle, J.-S. Pang, and R. E. Stone, *The Linear Complementarity Problem*, Classics in Applied Mathematics 60, SIAM, 2009, [doi:10.1137/1.9780898719000](https://doi.org/10.1137/1.9780898719000), positive semidefinite linear complementarity problems and convex quadratic programs.
- B. Brogliato, *Nonsmooth Mechanics: Models, Dynamics and Control*, 3rd ed., Springer, 2016, [doi:10.1007/978-3-319-28664-8](https://doi.org/10.1007/978-3-319-28664-8), Delassus operator and frictionless contact complementarity.
