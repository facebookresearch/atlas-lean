# Stefan quasi-steady conductive sea-ice growth law

Balancing latent heat release at the ice base against linear heat conduction through the ice gives Stefan's law: thickness squared grows linearly with accumulated freezing degree-days; an insulating snow cover strictly slows growth, and the law is the small-Stefan-number limit of the Neumann similarity solution.

Let sea ice of thickness $h(t) > 0$ float on seawater held at its freezing temperature $T_f$, with upper-surface temperature $T_s(t) \le T_f$ given as a piecewise continuous function of time $t \ge 0$. Let $k_i > 0$ be the thermal conductivity of ice, $\rho_i > 0$ its density and $L_f > 0$ the latent heat of fusion. Assume the quasi-steady approximation (ice heat capacity neglected, so the temperature profile in the ice is linear), no ocean heat flux to the ice base, and no surface melt. Basal growth then obeys

$$
\rho_i L_f\,\frac{dh}{dt} = \frac{k_i\,\bigl(T_f - T_s(t)\bigr)}{h}, \qquad h(0) = h_0 > 0,
$$

and the accumulated freezing degree-time is $\theta(t) = \int_0^t \bigl(T_f - T_s(s)\bigr)\,ds \ge 0$, in $\mathrm{K\,s}$ when $k_i$ is in SI units (freezing degree-days must be multiplied by $86400\,\mathrm{s}$ per day).

**Theorem.** Then the unique positive, locally absolutely continuous solution (satisfying the equation at every $t$ where $T_s$ is continuous, hence almost everywhere) is

$$
h(t) = \sqrt{h_0^2 + \frac{2k_i}{\rho_i L_f}\,\theta(t)} .
$$

With a snow layer of constant thickness $h_s \ge 0$ and conductivity $k_s > 0$ on top, conducting in series with the ice, with $T_s(t)$ now prescribed at the snow–air surface and $e = k_i h_s/k_s$, the solution is

$$
h(t) = -e + \sqrt{(h_0 + e)^2 + \frac{2k_i}{\rho_i L_f}\,\theta(t)},
$$

which for every $t$ with $\theta(t) > 0$ is strictly decreasing in $h_s$: snow strictly reduces ice growth.

**Neumann limit.** Take $h_0 = 0$ and a constant surface temperature with $\Delta T = T_f - T_s > 0$, ice specific heat $c_i > 0$ and diffusivity $\alpha_i = k_i/(\rho_i c_i)$. Freezing into water at $T_f$ is the mirror image $T \mapsto 2T_f - T$ of the [one-phase Stefan problem](../../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md), whose exact solution is $h_N(t) = 2\lambda\sqrt{\alpha_i t}$ with $\lambda e^{\lambda^2}\operatorname{erf}(\lambda) = \mathrm{St}/\sqrt{\pi}$ and $\mathrm{St} = c_i\Delta T/L_f$. Then, for every $t > 0$,

$$
\frac{h_N(t)^2}{h(t)^2} = \frac{2\lambda^2}{\mathrm{St}} \to 1 \qquad (\mathrm{St} \to 0^+),
$$

so Stefan's law is the limit in which the sensible heat stored in the ice is negligible against latent heat.

Proof sketch: the growth equation is $\frac{d}{dt}(h^2) = 2k_i(T_f - T_s)/(\rho_i L_f)$; integrate. With snow, the conductive flux is $(T_f - T_s)/(h/k_i + h_s/k_s)$, so $\frac{d}{dt}\bigl(h^2 + 2eh\bigr) = 2k_i(T_f - T_s)/(\rho_i L_f)$, and completing the square gives the formula; $\partial_e\bigl(\sqrt{(h_0 + e)^2 + K} - e\bigr) = (h_0 + e)/\sqrt{(h_0 + e)^2 + K} - 1 < 0$ for $K > 0$. For the Neumann limit, $h_N^2/h^2 = 4\lambda^2\alpha_i\rho_i L_f/(2k_i\Delta T) = 2\lambda^2/\mathrm{St}$; the root $\lambda$ tends to $0$ as $\mathrm{St} \to 0^+$ because $\lambda \mapsto \lambda e^{\lambda^2}\operatorname{erf}(\lambda)$ is a continuous increasing bijection of $[0, \infty)$, and $\lambda e^{\lambda^2}\operatorname{erf}(\lambda) = 2\lambda^2/\sqrt{\pi} + O(\lambda^4)$.

Scope: the law ignores brine (salinity-dependent conductivity and latent heat), ocean heat flux (which can give a finite equilibrium thickness in the [Semtner zero-layer model](semtner-zero-layer-sea-ice-thermodynamic-model.md), subject to its surface conditions), snow accumulation in time and radiative penetration; Leppäranta reviews these extensions.

## Depends on

- [Neumann similarity solution of the one-phase Stefan problem](../../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md)

## Proof depends on

- [Neumann similarity solution of the one-phase Stefan problem](../../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md)

## Sources

- J. Stefan, Über die Theorie der Eisbildung, insbesondere über die Eisbildung im Polarmeere, Ann. Phys. 278 (1891), 269–286, [DOI:10.1002/andp.18912780206](https://doi.org/10.1002/andp.18912780206)
- M. Leppäranta, A review of analytical models of sea-ice growth, Atmos.–Ocean 31 (1993), 123–138, [DOI:10.1080/07055900.1993.9649465](https://doi.org/10.1080/07055900.1993.9649465)
