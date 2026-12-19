# Beta-plane approximation and Coriolis parameter linearization

The beta-plane approximation is defined by replacing the spherical Coriolis parameter near a nonpolar reference latitude $\phi_0$ with its first-order Taylor polynomial $f_0 + \beta y$ in the northward distance $y = a(\phi - \phi_0)$, where $f_0 = 2\Omega\sin\phi_0$ and $\beta = 2\Omega\cos\phi_0/a > 0$.

Let $a > 0$, $\Omega > 0$ and $\phi_0 \in (-\pi/2, \pi/2)$; the tangent-plane construction is not applied at a pole. Let $f(y) = 2\Omega\sin(\phi_0 + y/a)$ for real $y$; physical meridional distances satisfy $\phi_0 + y/a \in [-\pi/2, \pi/2]$, and the formula extends analytically to all real $y$. The beta-plane parameter is

$$
f_{\beta}(y) = f_0 + \beta y, \qquad f_0 = 2\Omega\sin\phi_0, \qquad \beta = \frac{df}{dy}(0) = \frac{2\Omega\cos\phi_0}{a}.
$$

Because $\lvert f''(y)\rvert = 2\Omega\lvert\sin(\phi_0 + y/a)\rvert/a^2 \le 2\Omega/a^2$, the Lagrange form of Taylor's remainder bounds the error for every real $y$ of the extension:

$$
\lvert f(y) - f_0 - \beta y\rvert \le \frac{\Omega y^2}{a^2}.
$$

For $y \ne 0$ the error relative to the linear term is at most $\lvert y\rvert/(2a\cos\phi_0)$, and the error vanishes at $y = 0$; the approximation is accurate for meridional scales $L \ll a\cos\phi_0$. The case $\phi_0 = 0$ is the equatorial beta-plane with $f_0 = 0$ and $\beta = 2\Omega/a$, and setting $\beta = 0$ in the equations gives the $f$-plane model. On the beta-plane the momentum equations are written in Cartesian coordinates $(x, y)$ with $f$ replaced by $f_0 + \beta y$ and spherical metric terms omitted.

## Depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](thin-atmosphere-primitive-equations-and-traditional-approximation.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
