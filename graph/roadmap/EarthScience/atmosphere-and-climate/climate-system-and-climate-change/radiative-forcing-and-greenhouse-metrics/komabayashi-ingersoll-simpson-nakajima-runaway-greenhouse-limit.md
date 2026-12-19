# Komabayashi–Ingersoll and Simpson–Nakajima runaway greenhouse radiation limit

For a grey pure-steam atmosphere whose stratosphere is in two-stream radiative equilibrium and whose tropopause lies on the Clausius–Clapeyron saturation curve, the outgoing longwave flux on the cold branch of tropopause temperatures is bounded by an explicit limit; absorbed stellar flux above it admits no such equilibrium.

Let $\sigma > 0$ be the Stefan–Boltzmann constant, $g > 0$ gravity, $\kappa > 0$ a constant grey longwave mass absorption coefficient, and $D > 0$ the diffusivity factor of the [two-stream grey Schwarzschild equations](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md). The atmosphere is pure water vapour, so the column mass above the level of pressure $p$ is $p/g$ and the two-stream optical depth there is $\tau = D\kappa p/g$, with $\tau = 0$ at the top. Saturation follows the [integrated Clausius–Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md) with constant latent heat $L > 0$ and vapour gas constant $R_v > 0$: $p_{\mathrm{sat}}(T) = p_{\ast} e^{-a/T}$ for $T > 0$, where $a = L/R_v$ and $p_{\ast} = e_0 e^{a/T_0} > 0$ for a reference point $(T_0, e_0)$ with $T_0, e_0 > 0$ (cf. the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)). The saturation optical depth at temperature $T$ is therefore $\tau_{\mathrm{sat}}(T) = \tau_\infty e^{-a/T}$ with $\tau_\infty = D\kappa p_{\ast}/g > 0$.

**Matching condition.** Suppose the layer $0 \le \tau \le \tau_t$ above the tropopause is transparent to stellar radiation, receives no longwave radiation from space, $I^-(0) = 0$, and is in pure radiative equilibrium with constant net upward flux $F = I^+ - I^- > 0$, equal to the outgoing longwave flux $I^+(0)$. From the two-stream equations $dI^+/d\tau = I^+ - \sigma T^4$ and $dI^-/d\tau = -I^- + \sigma T^4$, radiative equilibrium $d(I^+ - I^-)/d\tau = 0$ gives $I^+ + I^- = 2\sigma T^4$, and $d(I^+ + I^-)/d\tau = I^+ - I^- = F$ with $(I^+ + I^-)(0) = F$ gives $I^+ + I^- = F(1 + \tau)$, so $\sigma T(\tau)^4 = \tfrac{F}{2}(1 + \tau)$ there (the top-boundary part of the [two-stream radiative-equilibrium profile](../../radiative-convective-equilibrium/eddington-grey-planetary-atmosphere.md), whose surface condition does not apply at a tropopause). A tropopause at temperature $T_t > 0$ on the saturation curve requires $\tau_t = \tau_{\mathrm{sat}}(T_t)$, that is, $F = \Phi(T_t)$ with

$$
\Phi(T) = \frac{2\sigma T^4}{1 + \tau_\infty e^{-a/T}}, \qquad T > 0.
$$

**Theorem (Komabayashi–Ingersoll limit).** Assume $\tau_\infty > 4e^5$. Then the equation $\tau_\infty e^{-a/T}(a - 4T) = 4T$ has exactly two roots $T_1 < T_2$ in $(0, a/4)$, with $T_1 < a/5 < T_2$; $\Phi$ is strictly increasing on $(0, T_1]$, strictly decreasing on $[T_1, T_2]$ and strictly increasing on $[T_2, \infty)$; and

$$
F_{\mathrm{KI}} := \max_{0 < T \le T_2} \Phi(T) = \Phi(T_1) = 2\sigma T_1^4\left(1 - \frac{4T_1}{a}\right).
$$

Consequently, for every $F \in (0, F_{\mathrm{KI}}]$ there is exactly one tropopause temperature $T_t \in (0, T_1]$ with $\Phi(T_t) = F$, while for $F > F_{\mathrm{KI}}$ no tropopause with $T_t \le T_2$ exists: no radiative-equilibrium stratosphere can be matched to a saturated tropopause on the cold branch, so an atmosphere absorbing more than $F_{\mathrm{KI}}$ cannot reach such an equilibrium on the cold branch (the runaway regime); matches on the hot branch $T_t > T_2$ are not excluded by the algebra but lie outside the model's validity. If instead $\tau_\infty \le 4e^5$, $\Phi$ is strictly increasing on $(0, \infty)$ and no such limit arises.

Proof sketch: the sign of $\Phi'(T)$ is that of $4T - \tau_{\mathrm{sat}}(T)(a - 4T)$, which is positive for $T \ge a/4$. On $(0, a/4)$ it is positive exactly where $k(T) = \tau_{\mathrm{sat}}(T)(a - 4T)/(4T) < 1$. One computes $\frac{d}{dT}\ln k = (a^2 - 5aT)/\bigl(T^2(a - 4T)\bigr)$, so $k$ increases on $(0, a/5]$, decreases on $[a/5, a/4)$, tends to $0$ at both ends, and has maximum $k(a/5) = \tau_\infty e^{-5}/4$. When this exceeds $1$, $k = 1$ at exactly two points, which are the two critical points of $\Phi$. At $T_1$, $1 + \tau_{\mathrm{sat}}(T_1) = a/(a - 4T_1)$, which gives the closed form of $F_{\mathrm{KI}}$.

**Tropospheric form (Simpson–Nakajima).** Consider separately an all-saturated pure-steam column, with no radiative stratosphere, above a black surface at temperature $T_s > 0$, so that the surface optical depth is $\tau_s = \tau_{\mathrm{sat}}(T_s) \in (0, \tau_\infty)$. At every level $\tau \in (0, \tau_s]$ the temperature is fixed by the saturation curve alone, $T_{\mathrm{sat}}(\tau) = a/\ln(\tau_\infty/\tau)$, independent of $T_s$. Integrating the upward two-stream equation from $I^+(\tau_s) = \sigma T_s^4$ gives the outgoing flux

$$
F(T_s) = \sigma T_s^4 e^{-\tau_s} + \int_0^{\tau_s}\sigma T_{\mathrm{sat}}(\tau)^4 e^{-\tau}\,d\tau, \qquad \frac{dF}{dT_s} = 4\sigma T_s^3\,e^{-\tau_{\mathrm{sat}}(T_s)} > 0,
$$

because the two moving-endpoint terms cancel ($T_{\mathrm{sat}}(\tau_s) = T_s$). Hence, in this constant-$L$ model, the outgoing flux is strictly increasing and has no finite asymptote: $\tau_{\mathrm{sat}}(T_s) \to \tau_\infty < \infty$, so the surface term grows without bound as $T_s \to \infty$. The Simpson–Nakajima plateau is the approximation valid on optically thick ranges: since $\tau_{\mathrm{sat}}$ is increasing, for $0 < T_1 < T_2$,

$$
0 < F(T_2) - F(T_1) \le \sigma\,e^{-\tau_{\mathrm{sat}}(T_1)}\bigl(T_2^4 - T_1^4\bigr),
$$

which is negligible once $\tau_{\mathrm{sat}}(T_1)$ is large. In the matched column with a radiative stratosphere above $\tau_t$, the part of the integral over $[0, \tau_t]$ uses the stratospheric profile $\sigma T^4 = \tfrac{F}{2}(1 + \tau)$ instead of $T_{\mathrm{sat}}$.

Validity: the constant-$L$ saturation law holds only well below the critical point of water, and for water vapour $a = L/R_v$ is roughly $5.4 \times 10^3\,\mathrm{K}$, so the branch $T \ge T_2 > a/5$ lies far outside the physical range; the limit $F_{\mathrm{KI}}$ is the relevant bound. The model neglects stellar absorption in the atmosphere, non-grey spectral windows, clouds and any non-condensing background gas. The matching construction behind $F_{\mathrm{KI}}$ follows Komabayasi and Ingersoll; the all-saturated column and its plateau follow the radiative–convective treatment of Nakajima, Hayashi and Abe.

## Depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md)
- [Radiative-equilibrium profile and surface temperature jump in a two-stream Eddington atmosphere](../../radiative-convective-equilibrium/eddington-grey-planetary-atmosphere.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Integrated Clausius-Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md)

## Proof depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md)
- [Integrated Clausius-Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md)

## Sources

- M. Komabayasi, Discrete Equilibrium Temperatures of a Hypothetical Planet with the Atmosphere and the Hydrosphere of One Component–Two Phase System under Constant Solar Radiation, J. Meteor. Soc. Japan 45 (1967), 137–139, [DOI:10.2151/jmsj1965.45.1_137](https://doi.org/10.2151/jmsj1965.45.1_137)
- A. P. Ingersoll, The Runaway Greenhouse: A History of Water on Venus, J. Atmos. Sci. 26 (1969), 1191–1198, [DOI:10.1175/1520-0469(1969)026<1191:TRGAHO>2.0.CO;2](https://doi.org/10.1175/1520-0469%281969%29026%3C1191:TRGAHO%3E2.0.CO;2)
- S. Nakajima, Y.-Y. Hayashi, and Y. Abe, A Study on the 'Runaway Greenhouse Effect' with a One-Dimensional Radiative–Convective Model, J. Atmos. Sci. 49 (1992), 2256–2266, [DOI:10.1175/1520-0469(1992)049<2256:ASOTGE>2.0.CO;2](https://doi.org/10.1175/1520-0469%281992%29049%3C2256:ASOTGE%3E2.0.CO;2)
