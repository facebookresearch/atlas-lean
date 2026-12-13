# Kuo's barotropic instability criterion

A zonal shear flow on a beta-plane can support an exponentially growing barotropic normal mode only if the meridional gradient of absolute vorticity $\beta - U''(y)$ changes sign somewhere in the channel.

Let $U \in C^2([y_1, y_2]; \mathbb{R})$ be a zonal shear flow in a beta-plane channel $[y_1, y_2]$ with constant meridional Coriolis gradient $\beta \in \mathbb{R}$, and consider a nontrivial normal-mode perturbation $\psi'(x, y, t) = \operatorname{Re}(\hat{\psi}(y) e^{ik(x - ct)})$ with zonal wavenumber $k > 0$, complex phase speed $c = c_r + i c_i \in \mathbb{C}$, and $\hat{\psi} \in C^2([y_1, y_2]; \mathbb{C})$ satisfying the Rayleigh–Kuo equation

$$
(U(y) - c)\left(\hat{\psi}''(y) - k^2 \hat{\psi}(y)\right) + \left(\beta - U''(y)\right)\hat{\psi}(y) = 0, \qquad \hat{\psi}(y_1) = \hat{\psi}(y_2) = 0.
$$

If the mode is unstable ($c_i > 0$), then the meridional gradient of basic absolute vorticity $\beta - U''(y)$ satisfies

$$
\int_{y_1}^{y_2} \frac{\beta - U''(y)}{|U(y) - c|^2}\,|\hat{\psi}(y)|^2\,dy = 0,
$$

and therefore $\beta - U''(y)$ must vanish and change sign at least once in $(y_1, y_2)$. In particular, if $\beta - U''(y) \ge 0$ everywhere on $[y_1, y_2]$ or $\beta - U''(y) \le 0$ everywhere on $[y_1, y_2]$, then the flow admits no exponentially growing normal mode. When $\beta = 0$, this reduces to Rayleigh's inflection-point criterion.

## Depends on

None.

## Proof depends on

None.

## Sources

- H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic atmosphere*, J. Meteorol. 6(2) (1949), 105–122, Section 3, eqs. (8)–(11), [DOI:10.1175/1520-0469(1949)006<0105:diotdn>2.0.co;2](https://doi.org/10.1175/1520-0469(1949)006<0105:diotdn>2.0.co;2).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 7.4, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.4.1, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
