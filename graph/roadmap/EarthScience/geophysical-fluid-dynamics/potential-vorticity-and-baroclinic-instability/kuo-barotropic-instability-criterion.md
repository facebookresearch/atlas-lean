# Kuo's barotropic instability criterion

Kuo (1949) states that a zonal shear flow on a beta-plane can support an exponentially growing barotropic normal mode only if the meridional gradient of absolute vorticity $\beta - U''(y)$ changes sign somewhere in the channel.

Let $y_1 < y_2$, let $U \in C^2([y_1, y_2]; \mathbb{R})$ be a zonal shear flow in a beta-plane channel $[y_1, y_2]$ with constant meridional Coriolis gradient $\beta \in \mathbb{R}$, and consider a normal-mode perturbation $\psi'(x, y, t) = \operatorname{Re}(\hat{\psi}(y) e^{ik(x - ct)})$ with zonal wavenumber $k > 0$, complex phase speed $c \in \mathbb{C}$ with $\operatorname{Im} c \neq 0$, and $\hat{\psi} \in C^2([y_1, y_2]; \mathbb{C})$, not identically zero, satisfying the Rayleigh–Kuo boundary-value problem

$$
(U(y) - c)\left(\hat{\psi}''(y) - k^2 \hat{\psi}(y)\right) + \left(\beta - U''(y)\right)\hat{\psi}(y) = 0, \qquad \hat{\psi}(y_1) = \hat{\psi}(y_2) = 0.
$$

Kuo (1949, Section 3, eqs. (8)–(11)) and Pedlosky (1987, Section 7.4) state that then $\beta - U''$ takes both signs in $(y_1, y_2)$: there are $y_+, y_- \in (y_1, y_2)$ with $\beta - U''(y_+) > 0$ and $\beta - U''(y_-) < 0$, and hence there is $y_s \in (y_1, y_2)$ with $\beta - U''(y_s) = 0$. In particular, they state that if $\beta - U''(y) \ge 0$ for every $y \in [y_1, y_2]$, or $\beta - U''(y) \le 0$ for every $y \in [y_1, y_2]$, then the flow admits no exponentially growing normal mode.

## Remarks

- Kuo (1949, Section 3, eqs. (8)–(11)) states the identity behind the criterion: for such a mode,

    $$
    \int_{y_1}^{y_2} \frac{\beta - U''(y)}{|U(y) - c|^2}\,|\hat{\psi}(y)|^2\,dy = 0.
    $$

- Kuo (1949, Section 3) frames the criterion for unstable modes, $\operatorname{Im} c > 0$; modes with $\operatorname{Im} c < 0$ are their complex conjugates, since $U$ and $\beta$ are real.
- Pedlosky (1987, Section 7.4) notes that for $\beta = 0$ the criterion reduces to Rayleigh's inflection-point criterion.

## Depends on

None.

## Proof depends on

None.

## Sources

- H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic atmosphere*, J. Meteorol. 6(2) (1949), 105–122, [DOI:10.1175/1520-0469(1949)006<0105:diotdn>2.0.co;2](https://doi.org/10.1175/1520-0469(1949)006<0105:diotdn>2.0.co;2), Section 3, eqs. (8)–(11) (not read; unverified).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3), Section 7.4 (not read; unverified).
