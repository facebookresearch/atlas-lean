# Transient climate response and ocean heat uptake efficiency

When deep-ocean heat uptake is proportional to surface warming with efficiency $\kappa > 0$, the warming at the time of carbon-dioxide doubling under a linear forcing ramp is at most $F_{2\times}/(\lambda + \kappa)$, strictly below the equilibrium sensitivity $F_{2\times}/\lambda$, with ratio $\lambda/(\lambda + \kappa)$ in the quasi-steady limit.

Let $\lambda > 0$ be the climate feedback (damping) parameter, equal to minus the total feedback parameter of the [equilibrium climate sensitivity](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md) page, let $F_{2\times} > 0$ be the effective forcing of doubled carbon dioxide, and let $\mathrm{ECS} = F_{2\times}/\lambda$. Let $C > 0$ be the heat capacity of the upper ocean mixed layer and $\kappa > 0$ the ocean heat uptake efficiency ($\mathrm{W\,m^{-2}\,K^{-1}}$), so that the heat flux into the deep ocean is $N_{\mathrm{deep}} = \kappa\,\Delta T$. Under a linear forcing ramp $F(t) = \dot{F}t$ with $\dot{F} > 0$ (the forcing of carbon dioxide increasing by a constant percentage per year, since forcing is logarithmic in concentration), the surface warming obeys

$$
C\,\frac{d\Delta T}{dt} = \dot{F}t - (\lambda + \kappa)\,\Delta T, \qquad \Delta T(0) = 0,
$$

and the model transient climate response is defined here as the point value $\mathrm{TCR} = \Delta T(t_{2\times})$ at the doubling time $t_{2\times} = F_{2\times}/\dot{F}$. The conventional diagnostic of comprehensive models is instead the 20-year mean warming centred on year 70 of an experiment in which carbon dioxide rises by $1\%$ per year; the point value is its idealized counterpart.

**Theorem.** Let $\tau' = C/(\lambda + \kappa)$ and $x = t_{2\times}/\tau' > 0$. Then

$$
\mathrm{TCR} = \frac{F_{2\times}}{\lambda + \kappa}\left[1 - \frac{1 - e^{-x}}{x}\right] < \frac{F_{2\times}}{\lambda + \kappa} < \mathrm{ECS}.
$$

In the quasi-steady limit $x \to \infty$ (mixed-layer adjustment fast compared with the ramp), $\mathrm{TCR} \to F_{2\times}/(\lambda + \kappa)$ and

$$
\frac{\mathrm{TCR}}{\mathrm{ECS}} \to \frac{\lambda}{\lambda + \kappa} \in (0, 1).
$$

Proof sketch: this is the [ramp solution of the zero-dimensional energy balance](zero-dimensional-thermal-inertia-and-step-forcing-response.md) with $\lambda$ replaced by $\lambda + \kappa$, evaluated at $t_{2\times}$. The bracket lies in $(0, 1)$ because $0 < (1 - e^{-x})/x < 1$ for $x > 0$, and $\lambda + \kappa > \lambda > 0$ gives the strict comparison with ECS.

Scope: $N_{\mathrm{deep}} = \kappa\Delta T$ is the limit of a two-box model in which the deep-ocean temperature has barely changed, valid over decades to about a century. As the deep ocean warms the uptake declines and, at the [two-box equilibrium](../../two-box-climate-response/two-box-equilibrium.md), both boxes reach $F/\lambda$, so the transient deficit is temporary; $\kappa$ is therefore not a constant over millennia. Here $\kappa$ measures only the flux into the deep ocean per kelvin; the total top-of-atmosphere uptake is $C\,d\Delta T/dt + \kappa\Delta T$, so ratios built from the total imbalance must include the mixed-layer term. Raper, Gregory and Stouffer use this framework to separate the roles of sensitivity and ocean heat uptake in the transient response.

## Depends on

- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)
- [The two-box equilibrium has both temperatures equal to F/λ](../../two-box-climate-response/two-box-equilibrium.md)
- [Zero-dimensional climate response to linear ramp forcing and asymptotic warming lag](zero-dimensional-thermal-inertia-and-step-forcing-response.md)

## Proof depends on

- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)
- [Zero-dimensional climate response to linear ramp forcing and asymptotic warming lag](zero-dimensional-thermal-inertia-and-step-forcing-response.md)

## Sources

- J. M. Gregory and P. M. Forster, Transient climate response estimated from radiative forcing and observed temperature change, J. Geophys. Res. 113 (2008), [DOI:10.1029/2008JD010405](https://doi.org/10.1029/2008JD010405)
- S. C. B. Raper, J. M. Gregory, and R. J. Stouffer, The Role of Climate Sensitivity and Ocean Heat Uptake on AOGCM Transient Temperature Response, J. Climate 15 (2002), 124–130, [DOI:10.1175/1520-0442(2002)015<0124:TROCSA>2.0.CO;2](https://doi.org/10.1175/1520-0442%282002%29015%3C0124:TROCSA%3E2.0.CO;2)
