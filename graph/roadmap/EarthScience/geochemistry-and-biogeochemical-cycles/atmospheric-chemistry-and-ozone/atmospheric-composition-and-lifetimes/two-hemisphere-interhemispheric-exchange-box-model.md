# Two-hemisphere trace-gas box model and interhemispheric gradient

In a two-box hemispheric budget with symmetric exchange rate $k_{\mathrm{ex}} = 1/\tau_{\mathrm{ex}}$, common first-order loss rate $k = 1/\tau$ and a source $E_N > 0$ only in the Northern box, the unique steady state has southern-to-northern burden ratio $m_S/m_N = k_{\mathrm{ex}}/(k_{\mathrm{ex}} + k) = \tau/(\tau + \tau_{\mathrm{ex}})$.

**Setting.** Let $m_N(t), m_S(t) \ge 0$ be the burdens of a trace gas in the Northern and Southern Hemispheres, treated as two well-mixed boxes of equal air mass. Assume constant sources $E_N > 0$ and $E_S \ge 0$, the same first-order loss frequency $k = 1/\tau > 0$ in both boxes, and interhemispheric exchange proportional to the burden difference with constant rate coefficient $k_{\mathrm{ex}} = 1/\tau_{\mathrm{ex}} > 0$:

$$
\frac{dm_N}{dt} = E_N - k\,m_N - k_{\mathrm{ex}}(m_N - m_S), \qquad \frac{dm_S}{dt} = E_S - k\,m_S - k_{\mathrm{ex}}(m_S - m_N).
$$

**Theorem.** The system has a unique equilibrium, and every solution converges to it exponentially. At equilibrium the total burden is $m_N + m_S = (E_N + E_S)\tau$, the burden difference is $m_N - m_S = (E_N - E_S)/(k + 2k_{\mathrm{ex}})$, and, when $E_S = 0$,

$$
\frac{m_S}{m_N} = \frac{k_{\mathrm{ex}}}{k_{\mathrm{ex}} + k} = \frac{\tau}{\tau + \tau_{\mathrm{ex}}} \in (0, 1), \qquad \frac{m_N - m_S}{m_N} = \frac{\tau_{\mathrm{ex}}}{\tau + \tau_{\mathrm{ex}}}.
$$

*Proof.* Adding the two equations, the exchange terms $-k_{\mathrm{ex}}(m_N - m_S)$ and $-k_{\mathrm{ex}}(m_S - m_N)$ cancel, so the total $s = m_N + m_S$ obeys the one-box budget $s' = (E_N + E_S) - ks$, which relaxes at rate $k$ to $(E_N + E_S)\tau$ by the steady-state lifetime theorem. Subtracting them, the signed difference $d = m_N - m_S$ obeys $d' = (E_N - E_S) - (k + 2k_{\mathrm{ex}})d$, a scalar relaxation with arbitrary real forcing $E_N - E_S$ and rate $k + 2k_{\mathrm{ex}} > 0$; by the explicit relaxation solution, $d(t) = d_{\mathrm{ss}} + (d(0) - d_{\mathrm{ss}})e^{-(k + 2k_{\mathrm{ex}})t}$ with $d_{\mathrm{ss}} = (E_N - E_S)/(k + 2k_{\mathrm{ex}})$, and it is the only solution, since the difference of two solutions $\delta$ obeys $(\delta\,e^{(k + 2k_{\mathrm{ex}})t})' = 0$ with $\delta(0) = 0$. The pair $(s, d)$ determines $(m_N, m_S)$, so the equilibrium is unique and both burdens converge at least as fast as $e^{-kt}$. With $E_S = 0$, the southern equation at equilibrium reads $(k + k_{\mathrm{ex}})m_S = k_{\mathrm{ex}}m_N$.

**Consequences.** The exchange coefficient $k_{\mathrm{ex}} = 1/\tau_{\mathrm{ex}}$ is the rate of mass transfer per unit burden difference; a pure interhemispheric contrast (no sources or sinks) decays as $e^{-2k_{\mathrm{ex}}t}$, with e-folding time $\tau_{\mathrm{ex}}/2$. A gas with a single first-order sink and a lifetime much longer than $\tau_{\mathrm{ex}}$ (about one year), such as a long-lived halocarbon, has only a small interhemispheric gradient, while a gas whose lifetime is short compared with $\tau_{\mathrm{ex}}$ stays mostly in its source hemisphere. Conversely, an observed gradient $m_N - m_S$ together with $\tau$ and $\tau_{\mathrm{ex}}$ determines the source asymmetry $E_N - E_S$, the basis of simple inverse estimates of northern emissions. Equal hemispheric masses, a common first-order loss frequency, and linear exchange are part of the statement; unequal losses, or a gas such as $\mathrm{CO_2}$ with several response times, change the formulas.

## Depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](steady-state-atmospheric-lifetime-and-parallel-sinks.md)

## Proof depends on

- [Steady-state atmospheric lifetime and harmonic sum of parallel sinks](steady-state-atmospheric-lifetime-and-parallel-sinks.md)
- [Explicit relaxation solution of the one-box energy balance](../../../atmosphere-and-climate/two-box-climate-response/scalar-relaxation.md)

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 3.2 and its problem on interhemispheric exchange; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
