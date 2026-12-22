# Fjørtoft's shear instability theorem

Fjørtoft (1950) states that for an inviscid zonal shear flow on a beta-plane to admit an exponentially growing normal mode, the absolute-vorticity gradient must not only vanish at some interior point $y_s$, but the product $(\beta - U''(y))(U(y) - U(y_s))$ must be positive somewhere in the channel.

Let $y_1 < y_2$, $U \in C^2([y_1, y_2]; \mathbb{R})$ and $\beta \in \mathbb{R}$, let $k > 0$ and $c \in \mathbb{C}$ with $\operatorname{Im} c \neq 0$, and suppose $\hat{\psi} \in C^2([y_1, y_2]; \mathbb{C})$, not identically zero, solves the Rayleigh–Kuo boundary-value problem

$$
(U(y) - c)\left(\hat{\psi}''(y) - k^2 \hat{\psi}(y)\right) + \left(\beta - U''(y)\right)\hat{\psi}(y) = 0, \qquad \hat{\psi}(y_1) = \hat{\psi}(y_2) = 0.
$$

Fjørtoft (1950, Section 3), Drazin and Reid (2004, Section 22, pp. 132–134) and Pedlosky (1987, Section 7.4) state that then:

1. for every $\gamma \in \mathbb{R}$ there is $y \in (y_1, y_2)$ with $(\beta - U''(y))(U(y) - \gamma) > 0$;
2. for every $y_s \in (y_1, y_2)$ with $\beta - U''(y_s) = 0$ there is $y \in (y_1, y_2)$ with $(\beta - U''(y))(U(y) - U(y_s)) > 0$.

## Remarks

- Drazin and Reid (2004, Section 22, pp. 132–134) state the identity behind both parts: for such a mode and every $\gamma \in \mathbb{R}$,

    $$
    \int_{y_1}^{y_2} \frac{\left(\beta - U''(y)\right)\left(U(y) - \gamma\right)}{|U(y) - c|^2}\,|\hat{\psi}(y)|^2\,dy = \int_{y_1}^{y_2} \left(|\hat{\psi}'(y)|^2 + k^2 |\hat{\psi}(y)|^2\right) dy > 0.
    $$

- Drazin and Reid (2004, Section 22, pp. 132–134) state the non-rotating case $\beta = 0$: then $U''(y)(U(y) - U(y_s)) < 0$ somewhere in $(y_1, y_2)$, so a monotonic velocity profile with a single inflection point $y_s$ must attain a maximum (not a minimum) of $|U'|$ at $y_s$ to be unstable.
- Modes with $\operatorname{Im} c < 0$ are the complex conjugates of modes with $\operatorname{Im} c > 0$, since $U$ and $\beta$ are real.

## Depends on

- [Kuo's barotropic instability criterion](kuo-barotropic-instability-criterion.md)

## Proof depends on

None.

## Sources

- R. Fjørtoft, *Application of integral theorems in deriving criteria of stability for laminar flows and for the baroclinic circular vortex*, Geofysiske Publikasjoner 17(6) (1950), 1–52, Section 3 (not read; unverified).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938), Section 22, pp. 132–134 (not read; unverified).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3), Section 7.4 (not read; unverified).
