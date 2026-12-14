# Gaussian plume dispersion equation and peak ground-level concentration

The method of images solves steady advection–diffusion $u\,\partial_x C = K_y\partial_y^2 C + K_z\partial_z^2 C$ for a point source of rate $Q$ at height $H > 0$ above a reflecting ground, giving the Gaussian plume formula, whose ground-level centerline concentration peaks where $\sigma_z(x) = H/\sqrt{2}$.

**Setting.** Let $x > 0$ be downwind distance, $y \in \mathbb{R}$ crosswind distance and $z \ge 0$ height. Assume a steady, horizontally uniform wind $u > 0$ along $x$, constant eddy diffusivities $K_y, K_z > 0$, along-wind diffusion negligible against advection (the slender-plume approximation), a passive nonreacting tracer, and a continuous point source of strength $Q > 0$ (mass per time) at $(0, 0, H)$, where $H > 0$ is the effective release height including plume rise. The concentration $C(x, y, z) \ge 0$ satisfies

$$
u\,\frac{\partial C}{\partial x} = K_y \frac{\partial^2 C}{\partial y^2} + K_z \frac{\partial^2 C}{\partial z^2}, \qquad x > 0,\ z > 0,
$$

with the totally reflecting ground condition $\partial C/\partial z = 0$ at $z = 0$, $C \to 0$ as $|y| \to \infty$ or $z \to \infty$, and the source condition that the downwind mass flux $\int_{-\infty}^{\infty}\int_0^\infty u\,C\,dz\,dy$ equals $Q$ for every $x > 0$ and that $u\,C(x, \cdot, \cdot)\,dy\,dz$ converges weakly to $Q\,\delta_{(0, H)}$ as $x \to 0^{+}$.

**Theorem.** With $\sigma_y(x)^2 = 2K_y x/u$ and $\sigma_z(x)^2 = 2K_z x/u$, the following nonnegative function satisfies the equation, the boundary conditions and the source condition:

$$
C(x, y, z) = \frac{Q}{2\pi u\,\sigma_y \sigma_z} \exp\left(-\frac{y^2}{2\sigma_y^2}\right) \left[\exp\left(-\frac{(z - H)^2}{2\sigma_z^2}\right) + \exp\left(-\frac{(z + H)^2}{2\sigma_z^2}\right)\right].
$$

Its ground-level centerline value $C(x, 0, 0) = Q\,(\pi u \sigma_y \sigma_z)^{-1}\exp(-H^2/(2\sigma_z^2))$ has exactly one maximum over $x > 0$, attained where $\sigma_z(x) = H/\sqrt{2}$, that is at $x_{\max} = uH^2/(4K_z)$, with value

$$
C_{\max} = \frac{2Q}{\pi e\, u H^2}\sqrt{\frac{K_z}{K_y}}.
$$

*Proof.* With travel time $t = x/u$, the equation becomes two independent one-dimensional diffusion equations in $y$ and $z$, whose fundamental solutions are Gaussians of variances $2K_y t$ and $2K_z t$. The image source of equal strength at $(0, 0, -H)$ makes the $z$ factor even about $z = 0$, so $\partial C/\partial z = 0$ there. The flux condition holds because $\int_{\mathbb{R}} e^{-y^2/(2\sigma_y^2)}\,dy = \sqrt{2\pi}\,\sigma_y$ and the two $z$ Gaussians integrate over $z \ge 0$ to $\int_{\mathbb{R}} e^{-(z - H)^2/(2\sigma_z^2)}\,dz = \sqrt{2\pi}\,\sigma_z$. For the inlet trace, $uC$ is $Q$ times the product of a normalized Gaussian in $y$ and the sum of two normalized Gaussians in $z$ centered at $\pm H$, with widths tending to $0$ as $x \to 0^{+}$; the one centered at $H > 0$ is an approximate identity, so $Q$ times it converges weakly to $Q\,\delta_{(0, H)}$, and the mass of the image Gaussian on $z \ge 0$ tends to $0$. At $y = z = 0$ the bracket equals $2e^{-H^2/(2\sigma_z^2)}$. Since $\sigma_y/\sigma_z = \sqrt{K_y/K_z}$ is constant, maximizing $C(x, 0, 0)$ amounts to maximizing $g(s) = s^{-2}e^{-H^2/(2s^2)}$ over $s = \sigma_z > 0$; $\frac{d}{ds}\ln g = -2/s + H^2/s^3$ is positive for $s < H/\sqrt{2}$ and negative beyond, and $\sigma_z$ increases strictly from $0$ to $\infty$ with $x$. Substituting $\sigma_z^2 = H^2/2$ and $\sigma_y = \sqrt{K_y/K_z}\,\sigma_z$ gives $C_{\max}$.

This page proves only that the formula is a solution; it does not address uniqueness. The peak ground concentration scales as $Q/(uH^2)$, which is the quantitative reason tall stacks lower ground-level pollution. Operational models keep the Gaussian form but take $\sigma_y(x)$ and $\sigma_z(x)$ from empirical stability-class curves; if $\sigma_z$ is continuous and strictly increasing from $0$ to $\infty$ and $\sigma_y/\sigma_z$ is constant, the peak is again unique and lies where $\sigma_z = H/\sqrt{2}$, whereas for $\sigma_y \propto \sigma_z^2$ the same calculation puts it where $\sigma_z = H/\sqrt{3}$. With constant diffusivities and $H = 0$, the ground concentration decreases monotonically downwind and has no interior maximum.

## Depends on

- [Point-release kernel solves the advection-diffusion-reaction equation](../../../not-yet-classified/point-release/point-release-solves-adr.md)

## Proof depends on

- [Point-release kernel solves the advection-diffusion-reaction equation](../../../not-yet-classified/point-release/point-release-solves-adr.md)

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 18.9.2–18.9.3 and Appendix 18.2
- S. P. Arya, Air Pollution Meteorology and Dispersion, Oxford University Press (1999), Sections 9.2 and 9.6
- J. M. Stockie, The Mathematics of Atmospheric Dispersion Modeling, SIAM Rev. 53 (2011), 349–372, Sections 3.2–3.3 (the anisotropic peak is the rescaled case), [DOI:10.1137/10080991X](https://doi.org/10.1137/10080991X)
