# Paden–Kahan subproblems for analytical inverse kinematics

Three canonical single- and two-axis rotation equations on $\mathbb{R}^3$ admit explicit necessary and sufficient geometric solvability conditions and closed-form angle formulas, forming the algebraic building blocks for analytical inverse kinematics of spatial open chains.

Let $\xi_1, \xi_2$ be zero-pitch revolute twists with unit axes $\omega_1, \omega_2 \in \mathbb{R}^3$ through points $r_1, r_2 \in \mathbb{R}^3$, so $e^{[\xi_i]\theta_i} x = r_i + e^{[\omega_i]\theta_i}(x - r_i)$. For $u, w \in \mathbb{R}^3$ and unit $\omega$, let $u' = u - (\omega^\top u)\omega$ and $w' = w - (\omega^\top w)\omega$ denote projections onto $\omega^\perp$.

1. **Subproblem 1 (rotation about a single axis).** Given $p, q \in \mathbb{R}^3$, set $u = p - r_1$ and $w = q - r_1$. The equation $e^{[\xi_1]\theta} p = q$ has a solution $\theta \in \mathbb{R}/2\pi\mathbb{Z}$ if and only if $\omega_1^\top u = \omega_1^\top w$ and $\|u'\|_2 = \|w'\|_2$. When $u' \ne 0$, the solution is unique modulo $2\pi$ and given by

    $$
    \theta = \operatorname{atan2}\big(\omega_1^\top (u' \times w'),\; (u')^\top w'\big);
    $$

    when $u' = w' = 0$, every $\theta \in \mathbb{R}/2\pi\mathbb{Z}$ solves the equation.

2. **Subproblem 2 (two consecutive rotations about intersecting axes).** Suppose $\omega_1 \times \omega_2 \ne 0$ and the axes intersect at $r = r_1 = r_2$. Let $u = p - r$ and $w = q - r$. The system $e^{[\xi_1]\theta_1} e^{[\xi_2]\theta_2} p = q$ is equivalent to finding an intermediate point $c = r + z$ on both rotation circles, written in the basis $(\omega_1, \omega_2, \omega_1 \times \omega_2)$ as $z = \alpha\omega_1 + \beta\omega_2 + \gamma(\omega_1 \times \omega_2)$ with

    $$
    \alpha = \frac{(\omega_1^\top \omega_2)(\omega_2^\top u) - \omega_1^\top w}{(\omega_1^\top \omega_2)^2 - 1}, \qquad \beta = \frac{(\omega_1^\top \omega_2)(\omega_1^\top w) - \omega_2^\top u}{(\omega_1^\top \omega_2)^2 - 1},
    $$

    $$
    \gamma^2 = \frac{\|u\|_2^2 - \alpha^2 - \beta^2 - 2\alpha\beta\,(\omega_1^\top \omega_2)}{\|\omega_1 \times \omega_2\|_2^2}.
    $$

    A real solution exists if and only if $\|u\|_2 = \|w\|_2$ and $\gamma^2 \ge 0$, yielding two intermediate points $c$ when $\gamma^2 > 0$, one when $\gamma^2 = 0$, and none when $\gamma^2 < 0$. Each $c$ determines $(\theta_1, \theta_2)$ via Subproblem 1: uniquely whenever $u \nparallel \omega_2$ and $w \nparallel \omega_1$ (giving $2$, $1$, or $0$ angle pairs), while if $u \parallel \omega_2$ (respectively $w \parallel \omega_1$) then $\theta_2$ (respectively $\theta_1$) is an arbitrary free angle.

3. **Subproblem 3 (rotation to a given distance).** Given $p, q \in \mathbb{R}^3$ and $\delta \ge 0$, let $u = p - r_1$, $w = q - r_1$, and $\delta'^2 = \delta^2 - |\omega_1^\top (p - q)|^2$. The equation $\|e^{[\xi_1]\theta} p - q\|_2 = \delta$ has a solution if and only if $\delta'^2 \ge 0$ and $\big|\|u'\|_2 - \|w'\|_2\big| \le \delta' \le \|u'\|_2 + \|w'\|_2$. When $u' \ne 0$ and $w' \ne 0$, the solutions are

    $$
    \theta = \theta_0 \pm \arccos\left(\frac{\|u'\|_2^2 + \|w'\|_2^2 - \delta'^2}{2\|u'\|_2 \|w'\|_2}\right), \qquad \theta_0 = \operatorname{atan2}\big(\omega_1^\top(u' \times w'),\; (u')^\top w'\big).
    $$

**Proof.** In part 1, $e^{[\omega_1]\theta}$ fixes the component along $\omega_1$ and rotates $u'$ by $\theta$ in $\omega_1^\perp$; hence equality holds iff the axial components and orthogonal radii match, and $\sin\theta = \omega_1^\top(u' \times w')/\|u'\|_2^2$, $\cos\theta = (u')^\top w'/\|u'\|_2^2$ give the $\operatorname{atan2}$ formula for $u' \ne 0$. In part 2, $e^{[\xi_2]\theta_2}p = c = e^{-[\xi_1]\theta_1}q$ requires $\|z\|_2 = \|u\|_2 = \|w\|_2$, $\omega_2^\top z = \omega_2^\top u$, and $\omega_1^\top z = \omega_1^\top w$; since $\omega_1 \times \omega_2 \ne 0$, the $2 \times 2$ Gram matrix of $(\omega_1, \omega_2)$ has determinant $1 - (\omega_1^\top \omega_2)^2 > 0$, uniquely fixing $(\alpha, \beta)$ and $\gamma^2$, after which part 1 resolves $(\theta_1, \theta_2)$ with the stated non-degeneracy conditions $u \nparallel \omega_2$ and $w \nparallel \omega_1$. In part 3, decomposing $e^{[\omega_1]\theta}u - w$ along $\omega_1$ and $\omega_1^\perp$ gives $\|e^{[\omega_1]\theta}u' - w'\|_2^2 = \delta'^2$, which by the law of cosines in $\omega_1^\perp$ yields the stated bounds and angles.

## Depends on

- [Rodrigues' formula and exponential coordinates of rotations](rodrigues-formula-and-exponential-coordinates-of-rotations.md)
- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Proof depends on

- [Rodrigues' formula and exponential coordinates of rotations](rodrigues-formula-and-exponential-coordinates-of-rotations.md)
- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Lie algebra so(3) and the cross-product isomorphism](lie-algebra-so3-and-cross-product-isomorphism.md)

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.3.2, Paden–Kahan subproblems 1–3, pp. 99–104.
