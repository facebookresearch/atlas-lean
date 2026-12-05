# Floating-base locomotion and zero-moment-point balance

For a floating-base legged robot in unilateral flat-ground contact ($z = 0$) with net positive vertical ground reaction force $F_z > 0$, the zero-moment point (center of pressure) $p_{\mathrm{ZMP}} = (-M_y/F_z,\, M_x/F_z,\, 0)$ lies inside the convex hull of the active ground contact points whenever all normal forces are nonnegative.

Consider a floating-base articulated robot with base pose $q_b \in \mathrm{SE}(3)$, actuated joint angles $q_a \in \mathbb{R}^{n_a}$, generalized velocity $\nu = (\mathcal{V}_b, \dot q_a) \in \mathbb{R}^{6 + n_a}$, and $m$ unilateral point contacts at positions $p_i = (x_i, y_i, 0)$ on the horizontal ground plane $z = 0$ exerting ground reaction forces $f_i = (f_{i,x}, f_{i,y}, f_{i,z}) \in \mathbb{R}^3$ ($f_{i,z} \ge 0$). By global Newton–Euler balance, the net ground reaction force and moment about the world origin are $F = \sum_{i=1}^m f_i$ and $M = \sum_{i=1}^m p_i \times f_i$ (equaling the net rate of change of linear and angular momentum minus gravity).

Assume $F_z = \sum_{i=1}^m f_{i,z} > 0$, and define the **Zero-Moment Point (ZMP)** (coinciding with the ground center of pressure on a flat horizontal support plane) as the unique point $p_{\mathrm{ZMP}} = (x_{\mathrm{ZMP}}, y_{\mathrm{ZMP}}, 0)$ where the horizontal tipping moments of the net ground wrench vanish:

$$
\big((M - p_{\mathrm{ZMP}} \times F)_x,\; (M - p_{\mathrm{ZMP}} \times F)_y\big) = (0, 0).
$$

Then:

1. **Explicit ZMP coordinates.**

    $$
    x_{\mathrm{ZMP}} = -\frac{M_y}{F_z}, \qquad y_{\mathrm{ZMP}} = \frac{M_x}{F_z}.
    $$

2. **Support-polygon convex-hull theorem.** With $f_{i,z} \ge 0$ for every contact $i$ and $F_z > 0$, $p_{\mathrm{ZMP}}$ is a convex combination of the contact positions $p_1, \dots, p_m$ with weights $\alpha_i = f_{i,z} / F_z$:

    $$
    p_{\mathrm{ZMP}} = \sum_{i=1}^m \frac{f_{i,z}}{F_z} p_i \in \operatorname{conv}\{p_1, \dots, p_m\}.
    $$

    Consequently, non-tipping unilateral flat-ground contact is dynamically feasible only if the ZMP computed from the robot's gravito-inertial wrench lies inside the support polygon $\operatorname{conv}\{p_1, \dots, p_m\}$.

**Proof.** For $p_{\mathrm{ZMP}} = (x, y, 0)$, $p_{\mathrm{ZMP}} \times F = (y F_z,\, -x F_z,\, x F_y - y F_x)$. Setting the $x$- and $y$-components of $M - p_{\mathrm{ZMP}} \times F$ to zero yields $M_x - y F_z = 0$ and $M_y + x F_z = 0$; dividing by $F_z > 0$ gives part 1. Next, because $p_i = (x_i, y_i, 0)$, the horizontal components of $p_i \times f_i$ are $(y_i f_{i,z},\, -x_i f_{i,z})$, so $M_x = \sum_i y_i f_{i,z}$ and $-M_y = \sum_i x_i f_{i,z}$. Dividing by $F_z = \sum_i f_{i,z} > 0$ yields $x_{\mathrm{ZMP}} = \sum_i \alpha_i x_i$ and $y_{\mathrm{ZMP}} = \sum_i \alpha_i y_i$ with $\alpha_i = f_{i,z}/F_z \ge 0$ and $\sum_i \alpha_i = 1$, proving part 2.

## Depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)

## Proof depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)

## Background

- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md): articulated multibody equations of motion.
- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md): invertibility of the floating-base mass matrix.

## Sources

- M. Vukobratović and B. Borovac, *Zero-Moment Point — Thirty Five Years of Its Life*, International Journal of Humanoid Robotics 1(1) (2004), 157–173, [doi:10.1142/S0219843604000083](https://doi.org/10.1142/S0219843604000083), zero-moment point definition and support-polygon criterion.
- E. R. Westervelt, J. W. Grizzle, C. Chevallereau, J. H. Choi, and B. Morris, *Feedback Control of Dynamic Bipedal Robot Locomotion*, CRC Press, 2007, [doi:10.1201/9781420053739](https://doi.org/10.1201/9781420053739), floating-base bipedal dynamics and ZMP.
