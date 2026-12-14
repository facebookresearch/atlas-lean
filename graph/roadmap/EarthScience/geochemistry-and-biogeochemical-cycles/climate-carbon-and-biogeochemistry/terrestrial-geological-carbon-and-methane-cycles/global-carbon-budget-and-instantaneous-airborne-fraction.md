# Global carbon budget and asymptotically constant airborne fraction under exponential emissions

For exponentially growing emissions $E(t)=E_0e^{rt}$ starting at $t=0$ in a linear impulse-response carbon cycle with at least one decaying mode, the instantaneous airborne fraction decreases strictly and converges exponentially to $a_0+\sum_ia_ir\tau_i/(1+r\tau_i)$, which is also the limit of the cumulative airborne fraction.

The annual global carbon budget balances anthropogenic sources against atmospheric growth and sinks,

$$
E_{\mathrm{FOS}}+E_{\mathrm{LUC}}=G_{\mathrm{ATM}}+S_{\mathrm{OCEAN}}+S_{\mathrm{LAND}}+B_{\mathrm{IM}},
$$

with fossil and land-use-change emissions on the left and the budget imbalance $B_{\mathrm{IM}}$ on the right, all in PgC per year; when $E_{\mathrm{FOS}}+E_{\mathrm{LUC}}\neq0$ the observed airborne fraction is $G_{\mathrm{ATM}}/(E_{\mathrm{FOS}}+E_{\mathrm{LUC}})$.

Model the atmospheric excess carbon as the linear response $C_A(t)=\int_0^tR(t-s)E(s)\,ds$ to total emissions starting at $t=0$, with $R(u)=a_0+\sum_{i=1}^na_ie^{-u/\tau_i}$, where $n\ge1$, $a_0\ge0$, $a_i>0$, $\tau_i>0$ and $a_0+\sum_ia_i=1$. Let $E(t)=E_0e^{rt}$ with $E_0>0$ and $r>0$. Define the instantaneous airborne fraction $\mathrm{AF}(t)=\dot C_A(t)/E(t)$ for $t\ge0$, with $\dot C_A(0)$ the right derivative, and for $t>0$ the [cumulative airborne fraction](../../carbon-cycle-feedbacks-and-impulse-response/cumulative-emissions-and-airborne-fraction.md) $\mathrm{CAF}(t)=C_A(t)/\int_0^tE(s)\,ds$; put $\mathrm{AF}_\infty=a_0+\sum_ia_i\,r\tau_i/(1+r\tau_i)$.

**Theorem.** (1) For all $t\ge0$,

$$
\mathrm{AF}(t)=\mathrm{AF}_\infty+\sum_{i=1}^n\frac{a_i}{1+r\tau_i}\,e^{-(r+1/\tau_i)t},
$$

so $\mathrm{AF}(0)=1$ and $\mathrm{AF}(t)$ decreases strictly to $\mathrm{AF}_\infty$, exponentially fast; at each finite time it still exceeds its limit. (2) $\mathrm{CAF}(t)\to\mathrm{AF}_\infty$ as $t\to\infty$. (3) $a_0\le\mathrm{AF}_\infty<1$, and $\mathrm{AF}_\infty$ is strictly increasing in $r$ and in each $\tau_i$. With no decaying mode ($a_0=1$) one has $\mathrm{AF}=\mathrm{CAF}=1$ identically. A nearly constant airborne fraction is therefore what a linear carbon cycle predicts after a long period of exponential emission growth.

## Depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)
- [Linear multi-reservoir carbon-cycle impulse response function](../../carbon-cycle-feedbacks-and-impulse-response/multi-reservoir-carbon-impulse-response.md)
- [Cumulative airborne fraction under a multi-reservoir impulse response](../../carbon-cycle-feedbacks-and-impulse-response/cumulative-emissions-and-airborne-fraction.md)

## Proof depends on

- [Linear multi-reservoir carbon-cycle impulse response function](../../carbon-cycle-feedbacks-and-impulse-response/multi-reservoir-carbon-impulse-response.md)

## Expansion

Differentiating under the integral, $\dot C_A(t)=R(0)E(t)+\int_0^tR'(u)E(t-u)\,du$ for $t\ge0$ (one-sided at $t=0$), and $R(0)=1$, so $\mathrm{AF}(t)=1-\sum_i(a_i/\tau_i)\int_0^te^{-(r+1/\tau_i)u}\,du$; evaluating the integrals gives (1). For (2), $C_A(t)=E(t)\int_0^tR(u)e^{-ru}\,du$ and $\int_0^tE=E_0(e^{rt}-1)/r$, so $\mathrm{CAF}(t)\to r\int_0^\infty R(u)e^{-ru}\,du=r\bigl(a_0/r+\sum_ia_i\tau_i/(1+r\tau_i)\bigr)=\mathrm{AF}_\infty$. Item (3) holds because $x\mapsto x/(1+x)$ is strictly increasing on $[0,\infty)$ with values below 1 and $n\ge1$ gives at least one such term. The exponential-mode argument behind the constant ratio is that of Raupach (2013); the finite-start transient in (1) is the specialization to emissions beginning at $t=0$.

## Sources

- M. R. Raupach, M. Gloor, J. L. Sarmiento, et al., The declining uptake rate of atmospheric CO2 by land and ocean sinks, Biogeosciences 11 (2014), 3453–3475, [DOI:10.5194/bg-11-3453-2014](https://doi.org/10.5194/bg-11-3453-2014)
- P. Friedlingstein, M. O'Sullivan, M. W. Jones, et al., Global Carbon Budget 2023, Earth Syst. Sci. Data 15 (2023), 5301–5369, [DOI:10.5194/essd-15-5301-2023](https://doi.org/10.5194/essd-15-5301-2023)
- M. R. Raupach, The exponential eigenmodes of the carbon-climate system, and their implications for ratios of responses to forcings, Earth Syst. Dynam. 4 (2013), 31–49, [DOI:10.5194/esd-4-31-2013](https://doi.org/10.5194/esd-4-31-2013)
