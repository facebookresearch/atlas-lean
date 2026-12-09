# Helical fiber transformation and Kier–Smith magic angle in muscular hydrostats

On a constant-volume muscular-hydrostat cylinder wrapped by $N > 0$ turns of a helical fiber at angle $\theta$ to the long axis, fiber length per turn is strictly minimized at the unique magic angle $\theta^* = \arctan(\sqrt{2}) \approx 54.74^\circ$, separating helical fibers whose contraction elongates the cylinder ($\theta > \theta^*$) from those whose contraction shortens it ($\theta < \theta^*$).

**Theorem (Kier–Smith magic helical angle).** Consider a constant-volume right circular cylinder of volume $V = \pi R^2 L = \pi R_0^2 L_0 > 0$ ($L > 0, R > 0$) wrapped uniformly by $N > 0$ complete turns of a helical muscle fiber on its lateral surface. Define the helical fiber pitch angle $\theta(L) \in (0, \pi/2)$ relative to the cylinder's longitudinal axis by $\tan\theta(L) = \frac{2\pi N R(L)}{L}$, and the helical fiber arc length per turn by

$$
\ell(L) = \sqrt{\left(\frac{L}{N}\right)^2 + (2\pi R(L))^2} = \sqrt{\frac{L^2}{N^2} + \frac{4\pi V}{L}}.
$$

Then:

**1. (Angle transformation law.)** Between any two constant-volume states $(L_0, R_0, \theta_0)$ and $(L, R, \theta)$,

$$
\frac{\tan\theta}{\tan\theta_0} = \left(\frac{L_0}{L}\right)^{3/2}.
$$

**2. (Unique global minimum at $\theta^* = \arctan\sqrt{2}$.)** The squared fiber length $g(L) = \ell(L)^2 = \frac{L^2}{N^2} + \frac{4\pi V}{L}$ is strictly convex on $(0, \infty)$ ($g''(L) = \frac{2}{N^2} + \frac{8\pi V}{L^3} > 0$) and has a unique stationary point and global minimizer $L^* = (2\pi V N^2)^{1/3} > 0$, characterized by

$$
\tan^2\theta(L^*) = 2 \qquad \Longleftrightarrow \qquad \theta^* = \arctan\bigl(\sqrt{2}\bigr) \approx 54.7356^\circ.
$$

**3. (Elongation versus shortening regimes.)** Because $\frac{d\ell}{dL} < 0$ for $L < L^*$ (equivalently $\theta > \theta^*$) and $\frac{d\ell}{dL} > 0$ for $L > L^*$ (equivalently $\theta < \theta^*$), active shortening of the helical fibers ($\delta\ell < 0$) elongates the hydrostat ($\delta L > 0$) if and only if $\theta > \theta^*$, and shortens the hydrostat ($\delta L < 0$) if and only if $\theta < \theta^*$.

## Depends on

- [Muscular-hydrostat constant-volume cylindrical kinematics](muscular-hydrostat-constant-volume-kinematics.md)

## Proof depends on

- [Muscular-hydrostat constant-volume cylindrical kinematics](muscular-hydrostat-constant-volume-kinematics.md)

## Sources

- W. M. Kier and K. K. Smith, "Tongues, tentacles and trunks: the biomechanics of movement in muscular-hydrostats", *Zoological Journal of the Linnean Society* 83 (1985), 307–324, Section "Helical muscle arrangements", [doi:10.1111/j.1096-3642.1985.tb01178.x](https://doi.org/10.1111/j.1096-3642.1985.tb01178.x).
- A. Goriely and M. Tabor, "Rotation, inversion and perversion in anisotropic elastic cylindrical tubes and membranes", *Proceedings of the Royal Society A* 469 (2013), 20130011, Section 3, [doi:10.1098/rspa.2013.0011](https://doi.org/10.1098/rspa.2013.0011).
