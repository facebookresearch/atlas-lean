# Equatorial moisture-mode dispersion and gross moist stability criterion for the MJO

In a linearized weak-temperature-gradient budget of column moist static energy, with precipitation relaxing to column moisture, a zonal plane wave grows exactly when the effective gross moist stability is negative enough to beat diffusion and propagates at the phase speed set by zonal moisture advection, eastward when that coupling is positive.

**Model.** Let $x \in \mathbb{R}/(2\pi a\mathbb{Z})$ be distance along the equator on a planet of radius $a > 0$, let $L_v > 0$ be the latent heat of vaporization, and let $W'(x, t)$ be the anomaly of column-integrated water vapour multiplied by $L_v$ ($\mathrm{J\,m^{-2}}$). Under the weak temperature gradient approximation the column dry static energy is steady, so the tendency of column moist static energy $h = c_pT + gz + L_v q$ (the quantity of the [moist static energy](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md) page) equals that of $W'$. The following closures are assumptions of the reduced model, not consequences of parcel conservation:

- precipitation relaxes to moisture: $L_v P' = W'/\tau_c$ with convective timescale $\tau_c > 0$;
- the column radiative heating and surface enthalpy flux anomalies are $r\,L_vP'$ and $e\,L_vP'$ with constants $r, e \in \mathbb{R}$;
- the vertical export of moist static energy is $M_n(1 + r)L_vP'$ with a prescribed constant $M_n$, which is the normalized gross moist stability (export per unit latent plus radiative driving) whenever $1 + r \ne 0$;
- horizontal moisture advection is represented by $-c\,\partial W'/\partial x$ with a constant effective zonal speed $c \in \mathbb{R}$ ($c > 0$ eastward), plus horizontal diffusion with coefficient $D \ge 0$.

With the effective gross moist stability $M_{\mathrm{eff}} = M_n(1 + r) - r - e$, the column budget is

$$
\frac{\partial W'}{\partial t} = -\frac{M_{\mathrm{eff}}}{\tau_c}\,W' - c\,\frac{\partial W'}{\partial x} + D\,\frac{\partial^2 W'}{\partial x^2} .
$$

**Theorem.** Let $k = s/a$ with $s \in \mathbb{Z}$, and $\hat{W} \in \mathbb{C}\setminus\{0\}$. Then the complex Fourier mode $W' = \hat{W}e^{i(kx - \omega t)}$ solves the budget if and only if

$$
\omega = \omega(k) = c\,k - i\left(\frac{M_{\mathrm{eff}}}{\tau_c} + D k^2\right),
$$

and real solutions are the real parts of these modes (sums of complex-conjugate pairs). The mode $k$ has growth rate $\operatorname{Im}\omega = -M_{\mathrm{eff}}/\tau_c - Dk^2$ and, for $k \ne 0$, phase speed $c$, eastward if and only if $c > 0$. A growing zonal mode ($s \ne 0$) exists if and only if $M_{\mathrm{eff}} < -D\tau_c/a^2$, which for $D = 0$ is $M_{\mathrm{eff}} < 0$. When $D > 0$ and this holds, the growing zonal modes are exactly those with $0 < |k| < \sqrt{-M_{\mathrm{eff}}/(D\tau_c)}$, and among them the gravest wavenumber $|s| = 1$ grows fastest. The zonal-mean mode $s = 0$, $\bar{W}(t) = \bar{W}(0)\,e^{-M_{\mathrm{eff}}t/\tau_c}$ with real $\bar{W}(0) \ne 0$, grows whenever $M_{\mathrm{eff}} < 0$, faster than every zonal mode when $D > 0$. For every real square-integrable initial condition $W'(\cdot, 0)$ with Fourier coefficients $\hat{W}_s(0)$, the series $\sum_s \hat{W}_s(0)\,e^{i(k_s x - \omega(k_s)t)}$ converges in $L^2$ for each $t \ge 0$ and defines the unique mild solution in $C\bigl([0, \infty); L^2\bigr)$; for $D = 0$ it is a translation at speed $c$ with exponential growth or decay, which need not be a classical solution when the data are not smooth.

Proof sketch: substituting the complex mode gives $-i\omega = -M_{\mathrm{eff}}/\tau_c - ick - Dk^2$, which is necessary and sufficient since $\hat{W} \ne 0$. The operator on the right is a Fourier multiplier on the circle with symbol $-i\omega(k)$, whose real part $\operatorname{Im}\omega(k)$ is bounded above, so it generates the stated strongly continuous semigroup on $L^2$; the growth statements are read off $\operatorname{Im}\omega$, which is strictly decreasing in $|k|$ when $D > 0$.

Scope: the constant-$c$ equation is an explicit reduction, not the full theory. A moisture mode exists because moisture, not temperature, carries the anomaly under weak temperature gradients, and negative effective gross moist stability means that radiative and surface-flux feedbacks outweigh the export of moist static energy. In Sobel and Maloney and in Adames and Kim, the propagation comes from advection of the mean moisture gradient by wind anomalies tied to the heating, which makes it scale-dependent and dispersive; that dispersion is not derived here.

## Depends on

- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Proof depends on

None.

## Sources

- A. H. Sobel and E. D. Maloney, Moisture Modes and the Eastward Propagation of the MJO, J. Atmos. Sci. 70 (2013), 187–192, [DOI:10.1175/JAS-D-12-0189.1](https://doi.org/10.1175/JAS-D-12-0189.1)
- Á. F. Adames and D. Kim, The MJO as a Dispersive, Convectively Coupled Moisture Wave: Theory and Observations, J. Atmos. Sci. 73 (2016), 913–941, [DOI:10.1175/JAS-D-15-0170.1](https://doi.org/10.1175/JAS-D-15-0170.1)
