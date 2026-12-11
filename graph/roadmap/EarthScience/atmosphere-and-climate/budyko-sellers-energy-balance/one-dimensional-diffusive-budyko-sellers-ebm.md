# One-dimensional diffusive Budyko–Sellers energy-balance model

The one-dimensional diffusive Budyko–Sellers model generalizes global energy balance to latitude by adding spherical meridional heat diffusion across sine-latitude $x = \sin\varphi \in [-1, 1]$ with a latitude-dependent ice line.

Let $x = \sin\varphi \in [-1, 1]$ denote the sine of latitude, with heat capacity $C > 0$, meridional heat diffusivity $D > 0$, global-mean insolation $Q > 0$, outgoing longwave coefficients $A, B > 0$, and an even, positive normalized insolation distribution $s \in C([-1, 1])$ satisfying $\int_0^1 s(x)\,dx = 1$. Let $a(x, T) = 1 - \alpha(x, T) \in (0, 1]$ denote the local coalbedo, either smooth in $T$ or a step function across an ice-edge threshold $T_{\mathrm{ice}}$ with coalbedo $a_f > a_i$ for $T > T_{\mathrm{ice}}$ and $T < T_{\mathrm{ice}}$, respectively.

The **one-dimensional diffusive Budyko–Sellers energy-balance equation** for the zonal-mean surface temperature $T(x, t)$ is the degenerate parabolic partial differential equation on $(-1, 1) \times (0, \infty)$:

$$
C\,\frac{\partial T}{\partial t} = \frac{\partial}{\partial x}\!\left(D(1 - x^2)\frac{\partial T}{\partial x}\right) + Q\,s(x)\,a(x, T) - (A + B\,T),
$$

subject to the polar no-flux boundary condition $(1 - x^2)\partial_x T(x, t) \to 0$ as $|x| \to 1$. For a hemispherically symmetric solution ($T(-x, t) = T(x, t)$), the boundary condition at the equator is $\partial_x T(0, t) = 0$, and an **ice-line latitude** $x_s \in (0, 1)$ is characterized by $T(x_s) = T_{\mathrm{ice}}$ with $T(x) > T_{\mathrm{ice}}$ for $|x| < x_s$ and $T(x) < T_{\mathrm{ice}}$ for $|x| > x_s$.

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)

## Proof depends on

None.

## Sources

- G. R. North, *Theory of energy-balance climate models*, J. Atmos. Sci. 32(11) (1975), 2033–2043, [DOI:10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2](https://doi.org/10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Sections 5.5 and 7.1, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
