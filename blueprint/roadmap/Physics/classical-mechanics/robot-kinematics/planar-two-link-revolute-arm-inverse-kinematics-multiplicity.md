# Analytical inverse kinematics multiplicity of the planar two-link revolute arm

For the unit-link planar 2R arm ($L_1 = L_2 = 1$), every interior workspace target $p \in \mathbb{R}^2$ with $0 < \|p\|_2 < 2$ has exactly two distinct inverse-kinematics solutions in $(\mathbb{R}/2\pi\mathbb{Z})^2$ (elbow-down and elbow-up), while the outer boundary $\|p\|_2 = 2$ has one and the folded origin $p = 0$ has a circle of solutions.

Let $p(\theta_1, \theta_2)$ be the forward kinematics of the unit-link planar 2R arm, and let $p^\star = (x, y) \in \mathbb{R}^2$ with $r = \|p^\star\|_2 = \sqrt{x^2 + y^2}$. Then the solution set in $(\mathbb{R}/2\pi\mathbb{Z})^2$ of $p(\theta_1, \theta_2) = p^\star$ is classified completely by $r$:

1. **Unreachable region ($r > 2$).** No solution exists.
2. **Interior workspace ($0 < r < 2$).** Setting $c_2 = (r^2 - 2)/2 \in (-1, 1)$ and $s_2 = \sqrt{1 - c_2^2} = \frac{r}{2}\sqrt{4 - r^2} > 0$, there are **exactly two** distinct solutions in $(\mathbb{R}/2\pi\mathbb{Z})^2$: an **elbow-down** branch $\theta_2^+ = \arccos(c_2) \in (0, \pi)$ and an **elbow-up** branch $\theta_2^- = -\arccos(c_2) \in (-\pi, 0)$, with shoulder angles

    $$
    \theta_1^\pm \equiv \operatorname{atan2}(y, x) - \operatorname{atan2}(\pm s_2,\; 1 + c_2) \pmod{2\pi},
    $$

    well-defined since $r > 0$ and $1 + c_2 = r^2/2 > 0$. In particular, for any target at radius $r = \sqrt{2}$ ($c_2 = 0$), the two solutions have $\theta_2 = \pm\pi/2$.

3. **Outer workspace boundary ($r = 2$).** There is a unique solution in $(\mathbb{R}/2\pi\mathbb{Z})^2$: $\theta_2 \equiv 0$ and $\theta_1 \equiv \operatorname{atan2}(y, x) \pmod{2\pi}$.
4. **Folded origin ($r = 0$).** The solution set is the one-dimensional self-motion circle $\{(\theta_1, \pi) : \theta_1 \in \mathbb{R}/2\pi\mathbb{Z}\}$.

**Proof.** From $\|p(\theta_1, \theta_2)\|_2^2 = 2 + 2\cos\theta_2$, any solution requires $\cos\theta_2 = (r^2 - 2)/2 \in [-1, 1]$, ruling out $r > 2$. For $r = 2$, $\cos\theta_2 = 1$ forces $\theta_2 \equiv 0$, so $p(\theta_1, 0) = 2(\cos\theta_1, \sin\theta_1) = (x, y)$ uniquely determines $\theta_1 \equiv \operatorname{atan2}(y, x)$. For $r = 0$, $\cos\theta_2 = -1$ forces $\theta_2 \equiv \pi$, and $p(\theta_1, \pi) = (0, 0)$ for every $\theta_1$. For $0 < r < 2$, $c_2 \in (-1, 1)$ gives exactly two angles $\theta_2^\pm \in (-\pi, \pi)$ with $\sin\theta_2^\pm = \pm s_2 \ne 0$. Letting $R(\theta_1) \in \mathrm{SO}(2)$ denote counterclockwise planar rotation by $\theta_1$,

$$
R(\theta_1) = \begin{bmatrix} \cos\theta_1 & -\sin\theta_1 \\ \sin\theta_1 & \cos\theta_1 \end{bmatrix},
$$

we have

$$
p(\theta_1, \theta_2^\pm) = R(\theta_1)\begin{bmatrix} 1 + c_2 \\ \pm s_2 \end{bmatrix}, \qquad \left\|\begin{bmatrix} 1 + c_2 \\ \pm s_2 \end{bmatrix}\right\|_2 = \sqrt{2 + 2c_2} = r > 0.
$$

Hence each choice of $\theta_2^\pm$ uniquely determines $\theta_1^\pm \pmod{2\pi}$ by the formula in part 2, and the two pairs are distinct because $\theta_2^+ \not\equiv \theta_2^- \pmod{2\pi}$.

## Depends on

- [Planar two-link revolute arm kinematic model](planar-two-link-revolute-arm-kinematic-model.md)
- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)

## Proof depends on

- [Planar two-link revolute arm kinematic model](planar-two-link-revolute-arm-kinematic-model.md)
- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)

## Expansion

Derived here, not stated in the sources: combined with $\det J = \sin\theta_2$ from the [Jacobian page](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md), the two solutions at radius $r = \sqrt{2}$ have the maximal manipulability $|\det J| = 1$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 6.1, Analytic inverse kinematics of a 2R planar arm, pp. 219–221.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.3.1, A planar example, pp. 97–98.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 2 (Kinematics), Two-link planar arm inverse kinematics.
