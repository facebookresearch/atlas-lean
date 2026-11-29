# Newtonian derivation of the Friedmann equation

A uniformly expanding ball of pressureless dust under Newtonian gravity obeys exactly the Friedmann equation $(\dot a/a)^2 = 8\pi G\rho/3 - k/a^2$ for its scale factor, with the curvature constant $k$ given by minus twice the energy per unit mass of a comoving shell, rescaled.

Let $G > 0$. Consider a ball of pressureless matter whose particles move radially as $r(t) = a(t)\, r_0$ for $r_0 \in [0, R_0]$, where $a \colon I \to (0, \infty)$ is $C^2$ on an open interval $I$, so the velocity field is $v = H(t)\, r$ with $H = \dot a / a$. Suppose the density $\rho(t)$ is uniform in the ball and each particle moves under the Newtonian gravitational field of the ball alone, which at radius $r$ inside is $-G\, \mathcal{M}(r)/r^2$ in the radial direction, $\mathcal{M}(r) = \tfrac{4\pi}{3}\rho\, r^3$ being the mass inside radius $r$.

1. Mass conservation gives $\rho(t)\, a(t)^3 = \rho(t_*)\, a(t_*)^3$ for all $t, t_* \in I$.
2. The equation of motion of every particle is equivalent to $\ddot a = -\dfrac{4\pi G}{3}\, \rho\, a$.
3. For a particle with $r_0 > 0$, the energy per unit mass $\mathcal{E}(r_0) = \tfrac12 \dot r^2 - G\mathcal{M}(r)/r$ is constant in time and equals $\mathcal{E}(r_0) = -\tfrac12 k\, r_0^2$ for a constant $k$ independent of $r_0$. Equivalently,

$$
\Big(\frac{\dot a}{a}\Big)^2 = \frac{8\pi G}{3}\, \rho - \frac{k}{a^2} .
$$

4. If $k = 0$ and $\dot a > 0$, then $a(t) = a_1 (t - t_0)^{2/3}$ for constants $a_1 > 0$ and $t_0$, and $H = 2/(3(t - t_0))$. If $k < 0$ and $\dot a > 0$ at one time, then $\dot a^2 \ge -k > 0$ for all later times, so the ball expands forever. If $k > 0$, then $a \le 8\pi G \rho a^3 / (3k)$, so the expansion stops and the ball recollapses.

The equation agrees with the first-order Friedmann equation of a homogeneous, isotropic relativistic model filled with dust, with $k$ the spatial curvature constant; the Newtonian derivation reproduces it but cannot determine the spatial geometry.

## Depends on

None.

## Proof depends on

- [Interior and exterior uniform-sphere potentials match at the surface](../../classical-mechanics/gravitation-and-orbits/uniform-sphere-potential-matches-at-surf.md): the interior potential of a uniform ball, whose gradient is the field $-G\mathcal{M}(r)\, r/r^3$ used in part 2

## Expansion

Part 1: the mass inside the comoving radius $a r_0$ is $\tfrac{4\pi}{3}\rho a^3 r_0^3$ and particles do not cross comoving shells. Part 2: $\ddot r = \ddot a\, r_0 = -G \tfrac{4\pi}{3}\rho a^3 r_0^3 / (a r_0)^2$. Part 3: multiply part 2 by $\dot a$ and use part 1 to integrate, $\tfrac12 \dot a^2 - \tfrac{4\pi G}{3}\rho a^2 = \text{const} = -k/2$; multiplying by $r_0^2$ gives $\mathcal{E}$. Part 4 integrates $\dot a^2 = C/a$ with $C = \tfrac{8\pi G}{3}\rho a^3$ constant, and the sign arguments read off part 3. Subgoals: mass conservation for a comoving flow, the shell theorem for a uniform ball, and the energy integral.

## Sources

- E. A. Milne, "A Newtonian Expanding Universe", *The Quarterly Journal of Mathematics* os-5 (1934), 64–72. [doi:10.1093/qmath/os-5.1.64](https://doi.org/10.1093/qmath/os-5.1.64)
- W. H. McCrea and E. A. Milne, "Newtonian Universes and the Curvature of Space", *The Quarterly Journal of Mathematics* os-5 (1934), 73–80. [doi:10.1093/qmath/os-5.1.73](https://doi.org/10.1093/qmath/os-5.1.73)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 1, "The expanding (Newtonian) universe", and lecture 2, "Matter and radiation dominated universes". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-1)
