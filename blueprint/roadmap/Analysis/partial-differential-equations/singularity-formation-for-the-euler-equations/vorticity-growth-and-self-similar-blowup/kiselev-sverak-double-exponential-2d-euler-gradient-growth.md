# Kiselev–Šverák double-exponential vorticity gradient growth in 2D Euler

On the unit disk, smooth odd-symmetric solutions of the two-dimensional incompressible Euler equations achieve genuine double-exponential-in-time growth of the vorticity gradient, proving sharpness of Yudovich's double-exponential upper bound.

**Theorem (Kiselev–Šverák).** Let $D := \{x \in \mathbb{R}^2 : |x| < 1\}$ be the open unit disk. There exists an absolute constant $c > 0$ and smooth initial vorticity data $\omega_0 \in C^\infty(\overline{D})$ (satisfying odd reflection symmetry $\omega_0(-x_1, x_2) = -\omega_0(x_1, x_2)$, nonnegativity $\omega_0 \ge 0$ in the right half-disk $D^+ := \{x \in D : x_1 > 0\}$, and $\|\nabla\omega_0\|_{L^\infty(D)} / \|\omega_0\|_{L^\infty(D)} > 1$) such that the unique global smooth solution of the two-dimensional incompressible Euler equations on $D$ satisfies

$$
\frac{\|\nabla \omega(t)\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \ge \left( \frac{\|\nabla \omega_0\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \right)^{c \exp\left( c \|\omega_0\|_{L^\infty(D)} t \right)}
$$

for all $t \ge 0$. In particular, since $\log(\|\nabla\omega_0\|_{L^\infty(D)} / \|\omega_0\|_{L^\infty(D)}) > 0$, there exist constants $c_1, c_2, c_3 > 0$ depending on $\omega_0$ such that $\|\nabla \omega(t)\|_{L^\infty(D)} \ge c_1 \exp(c_2 \exp(c_3 t))$ for all $t \ge 0$.

## Depends on

- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)

## Proof depends on

- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)

## Expansion

A complete expansion splits the Kiselev–Šverák proof into: (1) preservation of odd reflection symmetry and sign of $\omega$ in $D^+$ under 2D Euler transport; (2) the key Biot–Savart asymptotic lemma near the boundary stagnation point $(0, -1)$ (shifted to local coordinates on $\partial D$), showing $u_1(x) = -\frac{4}{\pi} x_1 \int_{Q(x)} \frac{y_1 y_2}{|y|^4} \omega(y) \, dy + B_1(x)$ with error controlled by $C |x| \|\omega_0\|_{L^\infty}$ up to an angular logarithmic factor; (3) monotone hyperbolic squeezing of the level set where $\omega = 1$ toward the boundary stagnation point $(0, -1)$ at exponential-in-time distance $\delta(t) \lesssim \delta_0^{\exp(ct)}$; and (4) the mean-value theorem giving $\|\nabla \omega(t)\|_{L^\infty} \gtrsim 1 / \delta(t)$.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Theorem 1.1, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
