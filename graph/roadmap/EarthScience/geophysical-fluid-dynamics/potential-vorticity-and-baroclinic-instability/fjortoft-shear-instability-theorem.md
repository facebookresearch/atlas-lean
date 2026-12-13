# Fjørtoft's shear instability theorem

For an inviscid zonal shear flow on a beta-plane to admit an exponentially growing normal mode, the absolute-vorticity gradient must not only vanish at some interior point $y_s$, but the product $(\beta - U''(y))(U(y) - U(y_s))$ must be positive somewhere in the channel.

Let $U \in C^2([y_1, y_2]; \mathbb{R})$ and $\beta \in \mathbb{R}$, and suppose $\hat{\psi} \in C^2([y_1, y_2]; \mathbb{C})$ is a nontrivial normal mode of the Rayleigh–Kuo equation

$$
(U(y) - c)\left(\hat{\psi}''(y) - k^2 \hat{\psi}(y)\right) + \left(\beta - U''(y)\right)\hat{\psi}(y) = 0, \qquad \hat{\psi}(y_1) = \hat{\psi}(y_2) = 0,
$$

with $k > 0$ and $\operatorname{Im}(c) > 0$. Then for every real constant $U_s \in \mathbb{R}$,

$$
\int_{y_1}^{y_2} \frac{\left(\beta - U''(y)\right)\left(U(y) - U_s\right)}{|U(y) - c|^2}\,|\hat{\psi}(y)|^2\,dy = \int_{y_1}^{y_2} \left(|\hat{\psi}'(y)|^2 + k^2 |\hat{\psi}(y)|^2\right) dy > 0.
$$

In particular, there exists $y_s \in (y_1, y_2)$ with $\beta - U''(y_s) = 0$, and for every such point $y_s$ there exists $y \in (y_1, y_2)$ with $(\beta - U''(y))(U(y) - U(y_s)) > 0$. In the non-rotating case $\beta = 0$, this states that $U''(y)(U(y) - U(y_s)) < 0$ somewhere in $(y_1, y_2)$, so a monotonic velocity profile with a single inflection point $y_s$ must attain a maximum (not a minimum) of $|U'(y)|$ at $y_s$ to be unstable.

## Depends on

- [Kuo's barotropic instability criterion](kuo-barotropic-instability-criterion.md)

## Proof depends on

None.

## Sources

- R. Fjørtoft, *Application of integral theorems in deriving criteria of stability for laminar flows and for the baroclinic circular vortex*, Geofysiske Publikasjoner 17(6) (1950), 1–52, Section 3.
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), Section 22, pp. 132–134, [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 7.4, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
