# Removed fraction is nonincreasing in turnaround

This page asks how the sample-to-answer turnaround time of a periodic screening programme affects the share of one infected person's infectiousness that isolation after a positive test removes.

Fix one infected person with nonnegative daily infectiousness $F(t)$, $t \in \mathbb{Z}$, not identically zero, and daily viral loads $V(t)$. A screening programme tests the person every $D \ge 1$ days on the days $t \equiv \varphi \pmod D$, with phase $\varphi$ uniform on $\{0, \dots, D - 1\}$ and independent of the infection. A test on day $t$ is positive if and only if $V(t) > L$, the limit of detection, and a positive test on day $t$ leads to isolation on day $t + T$, where $T \ge 0$ is the sample-to-answer turnaround time. A symptomatic person also self-isolates on day $t_s$ (set $t_s = +\infty$ otherwise). Let

$$\Delta_L = \{t : V(t) > L\}, \qquad \tau_\varphi = \min\{t \in \Delta_L : t \equiv \varphi \pmod D\}, \qquad t_{\mathrm{iso}} = \min(\tau_\varphi + T,\ t_s),$$

with $\min \emptyset = +\infty$, and define the fraction of infectiousness removed

$$r(\varphi; D, L, T) = \frac{\sum_{t \ge t_{\mathrm{iso}}} F(t)}{\sum_t F(t)}.$$

**Theorem.** For fixed $\varphi$, $D$, $L$ and $t_s$, $r$ is nonincreasing in the turnaround time $T$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Increasing $T$ moves $t_{\mathrm{iso}}$ later, and $F \ge 0$, so the removed tail shrinks.

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Results, "Impact of delayed test results" (Fig. 4), <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
