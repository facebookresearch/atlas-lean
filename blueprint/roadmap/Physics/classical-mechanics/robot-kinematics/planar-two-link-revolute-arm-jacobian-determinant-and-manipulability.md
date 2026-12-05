# Jacobian determinant and manipulability of the planar two-link revolute arm

For the unit-link planar 2R arm ($L_1 = L_2 = 1$), $\det J(\theta_1, \theta_2) = \sin\theta_2$ identically, so the Yoshikawa manipulability measure $w(\theta_1, \theta_2) = |\sin\theta_2|$ attains its global maximum $w = 1$ at $\theta_2 \equiv \pm\pi/2 \pmod{2\pi}$, while exact isotropy ($\sigma_1 = \sigma_2$) never occurs for equal link lengths.

Let $p(\theta_1, \theta_2)$ and $J(\theta_1, \theta_2) \in \mathbb{R}^{2 \times 2}$ be the forward kinematics and Jacobian of the planar 2R arm with $L_1 = L_2 = 1$. Then for all $(\theta_1, \theta_2) \in \mathbb{R}^2$:

1. **Jacobian determinant.**

    $$
    \det J(\theta_1, \theta_2) = \sin\theta_2.
    $$

2. **Squared reach and Jacobian trace.** $\|p(\theta_1, \theta_2)\|_2^2 = 2 + 2\cos\theta_2$ and $\operatorname{tr}(J J^\top) = 3 + 2\cos\theta_2$, both independent of $\theta_1$.
3. **Maximum Yoshikawa manipulability at $\theta_2 = \pm\pi/2$.** The Yoshikawa measure $w(\theta_1, \theta_2) = |\det J| = |\sin\theta_2| \le 1$ attains its global maximum $w = 1$ (with $\det J = 1$ at $\theta_2 = \pi/2$ and $\det J = -1$ at $\theta_2 = -\pi/2$) iff $\theta_2 \equiv \pm\pi/2 \pmod{2\pi}$. At $\theta_2 = \pm\pi/2$, the eigenvalues of $J J^\top$ are $(3 \pm \sqrt{5})/2$, the singular values are $\sigma_1 = (1 + \sqrt{5})/2$ and $\sigma_2 = (\sqrt{5} - 1)/2$ ($\sigma_1\sigma_2 = 1$), and $\kappa(J) = (3 + \sqrt{5})/2$.
4. **Non-isotropy for equal links.** For all $(\theta_1, \theta_2) \in \mathbb{R}^2$, the squared eigenvalue gap of $J J^\top$ satisfies

    $$
    (\sigma_1^2 - \sigma_2^2)^2 = \operatorname{tr}(J J^\top)^2 - 4\det(J J^\top) = 8\left(\cos\theta_2 + \frac{3}{4}\right)^2 + \frac{1}{2} \ge \frac{1}{2} > 0,
    $$

    so $L_1 = L_2 = 1$ has no kinematically isotropic configuration ($\sigma_1 = \sigma_2$); its minimum condition number $\kappa(J) = (1 + \sqrt{5})/2$ occurs at $\cos\theta_2 = -2/3$. For general link lengths $L_1, L_2 > 0$, $\det J = L_1 L_2 \sin\theta_2$, and exact isotropy ($\sigma_1 = \sigma_2$) holds if and only if $L_1 = \sqrt{2}\, L_2$ and $\theta_2 \equiv \pm 3\pi/4 \pmod{2\pi}$.

**Proof.** Expanding the $2 \times 2$ determinant with $\alpha = \theta_1 + \theta_2$ gives

$$
\det J = (-\sin\theta_1 - \sin\alpha)\cos\alpha + \sin\alpha(\cos\theta_1 + \cos\alpha) = \sin(\alpha - \theta_1) = \sin\theta_2.
$$

For part 2, $\|p\|_2^2 = 2 + 2\cos(\alpha - \theta_1) = 2 + 2\cos\theta_2$, and

$$
\operatorname{tr}(J J^\top) = \|J_{:1}\|_2^2 + \|J_{:2}\|_2^2 = \|p\|_2^2 + 1 = 3 + 2\cos\theta_2.
$$

Part 3 follows from the characteristic polynomial $\lambda^2 - 3\lambda + 1 = 0$ at $\theta_2 = \pm\pi/2$, whose roots are $(3 \pm \sqrt{5})/2 = ((1 \pm \sqrt{5})/2)^2$. For part 4, setting $c = \cos\theta_2 \in [-1, 1]$ gives $(3 + 2c)^2 - 4(1 - c^2) = 8(c + 3/4)^2 + 1/2 > 0$; minimizing $\kappa + \kappa^{-1} = (3 + 2c)/\sqrt{1 - c^2}$ on $(-1, 1)$ gives derivative $(3c + 2)/(1 - c^2)^{3/2} = 0$ uniquely at $c = -2/3$, where $\kappa + \kappa^{-1} = \sqrt{5}$ and $\kappa = (1 + \sqrt{5})/2$. For general $L_1, L_2 > 0$, the columns $J_1, J_2$ satisfy $J_1^\top J_2 = L_2^2 + L_1 L_2 \cos\theta_2$, $\|J_1\|_2^2 = L_1^2 + 2 L_1 L_2 \cos\theta_2 + L_2^2$, and $\|J_2\|_2^2 = L_2^2$; exact isotropy ($J^\top J = \sigma^2 I_2$, i.e., $J_1^\top J_2 = 0$ and $\|J_1\|_2^2 = \|J_2\|_2^2$) holds iff $L_1\cos\theta_2 = -L_2$ and $L_1^2 + 2 L_1 L_2\cos\theta_2 = 0$, which forces $L_1^2 = 2 L_2^2$ and $\cos\theta_2 = -1/\sqrt{2}$.

## Depends on

- [Planar two-link revolute arm kinematic model](planar-two-link-revolute-arm-kinematic-model.md)
- [Yoshikawa manipulability ellipsoid and measure](yoshikawa-manipulability-ellipsoid-and-measure.md)

## Proof depends on

- [Planar two-link revolute arm kinematic model](planar-two-link-revolute-arm-kinematic-model.md)
- [Yoshikawa manipulability ellipsoid and measure](yoshikawa-manipulability-ellipsoid-and-measure.md)

## Sources

- T. Yoshikawa, *Manipulability of Robotic Mechanisms*, International Journal of Robotics Research 4(2) (1985), 3–9, [doi:10.1177/027836498500400201](https://doi.org/10.1177/027836498500400201), Section 3 (planar two-link arm $\det J = L_1 L_2 \sin\theta_2$, max manipulability at $\theta_2 = \pm\pi/2$), pp. 6–7.
- J. K. Salisbury and J. J. Craig, *Articulated Hands: Force Control and Kinematic Issues*, International Journal of Robotics Research 1(1) (1982), 4–17, [doi:10.1177/027836498200100102](https://doi.org/10.1177/027836498200100102), Section 4 (isotropy condition $L_1/L_2 = \sqrt{2}$ at $\theta_2 = \pm 3\pi/4$), pp. 11–14.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.4, Manipulability of a 2R planar arm, pp. 196–199.
