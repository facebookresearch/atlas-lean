# Linear multi-reservoir carbon-cycle impulse response function

A linear multi-reservoir carbon-cycle impulse response function represents the atmospheric fraction remaining after a unit pulse of carbon dioxide as a convex sum of an unremoved equilibrium fraction and decaying exponentials across oceanic and biospheric exchange timescales.

Let $m \ge 1$, let $a_0 \ge 0$ and $a_1, \dots, a_m > 0$ satisfy the unit-pulse normalization $a_0 + \sum_{i=1}^m a_i = 1$, and let $0 < \tau_1 < \dots < \tau_m$ be reservoir adjustment timescales (arising from eigenmodes of linearized [multi-reservoir carbon transfers](../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md), [conservative box models](../box-models-with-internal-transfers/has-deriv-at-total-stock.md), and [air–water gas exchange](../../../Chemistry/solutions-and-aqueous-equilibria/air-water-gas-exchange/air-water-difference-eq-exp-growth-path.md)).

The **multi-exponential carbon-cycle impulse response function (IRF)** $G : [0, \infty) \to [a_0, 1]$ is

$$
G(t) = a_0 + \sum_{i=1}^m a_i \exp\!\left(-\frac{t}{\tau_i}\right).
$$

For an emission-rate history $E \in C([0, T])$ starting from pre-industrial equilibrium atmospheric carbon $C_0$, the linearized atmospheric carbon anomaly is given by the causal convolution

$$
\Delta C_A(t) = C_A(t) - C_0 = \int_0^t G(t - s)\,E(s)\,ds \qquad (t \in [0, T]),
$$

equivalently decomposing $\Delta C_A(t) = \sum_{i=0}^m c_i(t)$ into independent reservoir modes solving $\dot{c}_0 = a_0 E$ and $\dot{c}_i = a_i E - c_i/\tau_i$ ($i = 1, \dots, m$) with $c_i(0) = 0$.

## Depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)
- [Only external sources change the total stock](../box-models-with-internal-transfers/has-deriv-at-total-stock.md)
- [The air–water disequilibrium is an exponential in time](../../../Chemistry/solutions-and-aqueous-equilibria/air-water-gas-exchange/air-water-difference-eq-exp-growth-path.md)

## Proof depends on

None.

## Sources

- F. Joos et al., *Carbon dioxide and climate impulse response functions for the computation of greenhouse gas metrics: a multi-model analysis*, Atmos. Chem. Phys. 13(5) (2013), 2793–2825, Section 2 and Table 5, [DOI:10.5194/acp-13-2793-2013](https://doi.org/10.5194/acp-13-2793-2013).
- M. R. Raupach, *The exponential eigenmodes of the carbon–climate system, and their implications for ratios of responses to forcings*, Earth Syst. Dyn. 4(1) (2013), 31–49, [DOI:10.5194/esd-4-31-2013](https://doi.org/10.5194/esd-4-31-2013).
