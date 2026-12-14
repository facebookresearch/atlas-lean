# Twomey first indirect cloud-albedo susceptibility

At fixed liquid water path and cloud thickness, cloud optical depth scales as the cube root of droplet number concentration; with the two-stream conservative-scattering albedo, the albedo susceptibility to the logarithm of droplet number equals one third of albedo times one minus albedo, maximized exactly at albedo one half.

Let a plane-parallel liquid cloud of geometric thickness $H > 0$ have liquid water path $W > 0$ (kg m^-2) and uniform liquid water content $W/H$, consisting of $N_d > 0$ droplets per unit volume, all of radius $r_e > 0$, of liquid water density $\rho_w > 0$, so that $W/H = \tfrac{4}{3}\pi r_e^3 \rho_w N_d$. Assume droplets large compared with the wavelength (extinction efficiency $Q_{\mathrm{ext}} = 2$), so the cloud [optical depth](../../optical-depth-and-transmission/optical-depth.md) is $\tau_c = 2\pi r_e^2 N_d H$. Assume the cloud albedo is the two-stream conservative-scattering value

$$
A_c = \frac{\tau_c}{\tau_c + \gamma}, \qquad \gamma = \frac{2}{1 - g} > 0,
$$

with asymmetry parameter $g \in [0, 1)$.

**Theorem.** Then

$$
\tau_c = \frac{3W}{2\rho_w r_e} = \frac{3}{2}\left(\frac{4\pi}{3}\right)^{1/3} \rho_w^{-2/3}\, W^{2/3} H^{1/3} N_d^{1/3},
$$

so at fixed $W$ and $H$ one has $\partial \ln \tau_c / \partial \ln N_d = 1/3$, and the albedo susceptibility is

$$
\frac{\partial A_c}{\partial \ln N_d} = \frac{1}{3} A_c (1 - A_c), \qquad \text{equivalently} \qquad \frac{\partial A_c}{\partial N_d} = \frac{A_c(1 - A_c)}{3 N_d}.
$$

Within this closure (and at fixed $g$), over the range $A_c \in (0, 1)$ the susceptibility $\tfrac{1}{3}A_c(1 - A_c)$ is strictly positive, attains its unique maximum $1/12$ at $A_c = 1/2$ (that is, at $\tau_c = \gamma$), and tends to $0$ in the formal limits $A_c \to 0$ and $A_c \to 1$; these extremes need not be attained within the geometric-optics regime as droplet radius varies, since $Q_{\mathrm{ext}} = 2$ requires droplets much larger than the wavelength.

Proof sketch: eliminating $r_e = \bigl(3W/(4\pi\rho_w N_d H)\bigr)^{1/3}$ gives the power law. Since $dA_c/d\tau_c = \gamma/(\tau_c + \gamma)^2$, one gets $dA_c/d\ln\tau_c = \tau_c\gamma/(\tau_c + \gamma)^2 = A_c(1 - A_c)$, and the chain rule with $d\ln\tau_c/d\ln N_d = 1/3$ gives the susceptibility; $x(1 - x)$ is strictly concave with vertex at $x = 1/2$.

Scope: the result isolates the albedo (first indirect) effect, holding liquid water path and thickness fixed. Responses of $W$, $H$ or cloud fraction to droplet number (cloud-lifetime and entrainment adjustments) are rapid adjustments in the effective-forcing framework and are not part of this statement; for polydisperse droplets, $r_e$ is the effective radius and the cube-root law holds with a constant shape factor.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)

## Proof depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)

## Sources

- S. Twomey, The Influence of Pollution on the Shortwave Albedo of Clouds, J. Atmos. Sci. 34 (1977), 1149–1152, [DOI:10.1175/1520-0469(1977)034<1149:TIOPOT>2.0.CO;2](https://doi.org/10.1175/1520-0469%281977%29034%3C1149:TIOPOT%3E2.0.CO;2)
- S. Twomey, Aerosols, clouds and radiation, Atmos. Environ. 25A (1991), 2435–2442, [DOI:10.1016/0960-1686(91)90159-5](https://doi.org/10.1016/0960-1686%2891%2990159-5)
