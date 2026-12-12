# North's two-mode Legendre solution of the 1D diffusive EBM

Projecting the steady hemispherically symmetric one-dimensional diffusive Budyko–Sellers model onto the first two even Legendre polynomials $P_0(x) = 1$ and $P_2(x) = (3x^2 - 1)/2$ yields an explicit closed-form relation between insolation $Q$ and ice-line sine-latitude $x_s$.

Let $D, A, B > 0$ and $T_{\mathrm{ice}} \in \mathbb{R}$ in the [one-dimensional diffusive Budyko–Sellers model](one-dimensional-diffusive-budyko-sellers-ebm.md), and denote by $\mathcal{L}u = -\frac{d}{dx}\bigl((1 - x^2)\frac{du}{dx}\bigr)$ the spherical Legendre operator on $[-1, 1]$. For an ice line $x_s \in [0, 1]$ with step coalbedo $a(x, x_s)$ equal to $a_f$ on $[0, x_s)$ and $a_i$ on $(x_s, 1]$ ($0 < a_i < a_f \le 1$), define the Legendre projections of the absorbed insolation profile $s(x)a(x, x_s)$:

$$
H_0(x_s) = \int_0^1 s(x)\,a(x, x_s)\,dx, \qquad H_2(x_s) = 5 \int_0^1 s(x)\,a(x, x_s)\,P_2(x)\,dx.
$$

Then $\mathcal{L}P_0 = 0$ and $\mathcal{L}P_2 = 6 P_2$, so the two-mode Galerkin steady state $T(x) = T_0 + T_2 P_2(x)$ satisfies the mode equations

$$
B T_0 + A = Q H_0(x_s), \qquad (6D + B) T_2 = Q H_2(x_s).
$$

Whenever the denominator $H_0(x_s) + \frac{B}{6D + B} H_2(x_s) P_2(x_s)$ is positive, the ice-line condition $T(x_s) = T_{\mathrm{ice}}$ determines $Q$ uniquely as an explicit function of $x_s$:

$$
Q(x_s) = \frac{A + B T_{\mathrm{ice}}}{H_0(x_s) + \dfrac{B}{6D + B}\,H_2(x_s)\,P_2(x_s)}.
$$

For example, with $s(x) = 1 - 0.482\,P_2(x)$, $a_f = 0.697$, $a_i = 0.38$, $A = 203.3$, $B = 2.09$, $D = 0.649$, and $T_{\mathrm{ice}} = -10\,^\circ\mathrm{C}$, the curve $Q(x_s)$ is nonmonotone on $(0, 1)$ with a local minimum near $x_s \approx 0.56$ (snowball collapse) and a local maximum near $x_s \approx 0.90$ (small-ice-cap instability), whereas sufficiently large diffusivity (e.g., $D = 2.0$) makes $Q(x_s)$ monotone.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)

## Sources

- G. R. North, *Theory of energy-balance climate models*, J. Atmos. Sci. 32(11) (1975), 2033–2043, Sections 2–4, [DOI:10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2](https://doi.org/10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Sections 5.8 and 5.13, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
