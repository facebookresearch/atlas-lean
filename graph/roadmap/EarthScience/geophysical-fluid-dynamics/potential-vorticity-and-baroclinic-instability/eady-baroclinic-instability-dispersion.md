# Eady model of baroclinic instability and short-wave cutoff

A uniformly sheared Boussinesq $f$-plane zonal flow between two rigid lids with constant stratification is baroclinically unstable to edge-wave modes if and only if the dimensionless total wavenumber lies strictly below Eady's short-wave cutoff $\mu_c \approx 2.39936$.

Let $H, N, f_0, \Lambda > 0$, set $\beta = 0$, and consider the basic flow $U(z) = \Lambda z$ on $z \in [0, H]$ in the linearized [3D QGPV system](quasi-geostrophic-potential-vorticity-equation.md) (for which $\bar{q}_y \equiv 0$, while $+U_z|_{z=H} = +\Lambda$ and $-U_z|_{z=0} = -\Lambda$ have opposite signs, satisfying the [Charney–Stern–Pedlosky criterion](charney-stern-pedlosky-instability-criterion.md)). Seek zero-interior-PV modes $\psi' = \operatorname{Re}(\hat{\psi}(z) e^{i(kx + ly - kct)})$ with $k > 0$, $l \in \mathbb{R}$, baroclinic deformation radius $L_d = NH/f_0 > 0$, and dimensionless wavenumber $\mu = L_d \sqrt{k^2 + l^2} > 0$.

**Eady dispersion relation.** Interior zero-PV perturbation requires $\hat{\psi}''(z) - (\mu/H)^2 \hat{\psi}(z) = 0$, and enforcing the linearized buoyancy conditions at $z = 0$ and $z = H$ yields

$$
c = \frac{\Lambda H}{2} \pm \frac{\Lambda H}{\mu}\sqrt{\left(\frac{\mu}{2} - \tanh\frac{\mu}{2}\right)\left(\frac{\mu}{2} - \coth\frac{\mu}{2}\right)}.
$$

**Short-wave cutoff.** Since $\tanh(\mu/2) < \mu/2$ for all $\mu > 0$, the radicand is negative (yielding a conjugate pair of growing and decaying modes with phase speed $\operatorname{Re}(c) = \Lambda H/2$) if and only if $\mu/2 < \coth(\mu/2)$, equivalently $0 < \mu < \mu_c$, where $\mu_c \approx 2.39936$ is the unique positive root of $\mu/2 = \coth(\mu/2)$. All shorter waves ($\mu \ge \mu_c$) are neutrally stable.

**Fastest-growing mode.** For $l = 0$ ($\mu = k L_d$), the growth rate on $(0, \mu_c)$ is

$$
\sigma(\mu) = k\operatorname{Im}(c) = \frac{f_0 \Lambda}{N}\sqrt{\left(\coth\frac{\mu}{2} - \frac{\mu}{2}\right)\left(\frac{\mu}{2} - \tanh\frac{\mu}{2}\right)},
$$

which attains its unique maximum $\sigma_{\max} \approx 0.3098\,f_0\Lambda/N$ at $\mu_{\max} \approx 1.6061$.

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Charney–Stern–Pedlosky necessary condition for baroclinic instability](charney-stern-pedlosky-instability-criterion.md)

## Proof depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Charney–Stern–Pedlosky necessary condition for baroclinic instability](charney-stern-pedlosky-instability-criterion.md)

## Sources

- E. T. Eady, *Long waves and cyclone waves*, Tellus 1(3) (1949), 33–52, [DOI:10.3402/tellusa.v1i3.8507](https://doi.org/10.3402/tellusa.v1i3.8507).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.5, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 7.7, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
