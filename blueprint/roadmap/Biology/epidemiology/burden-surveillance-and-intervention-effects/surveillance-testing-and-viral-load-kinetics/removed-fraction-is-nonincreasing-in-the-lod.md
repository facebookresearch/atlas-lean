# Removed fraction is nonincreasing in the LOD

This page asks how the limit of detection (LOD) of the test used in a periodic screening programme affects the share of one infected person's infectiousness that isolation after a positive test removes.

Fix one infected person, infected on day $t_0 \in \mathbb{Z}$, with daily viral loads $V(t) \ge 0$ and nonnegative daily infectiousness $F(t)$, $t \in \mathbb{Z}$, such that $V(t) = F(t) = 0$ for every $t < t_0$ and $0 < \sum_t F(t) < \infty$. A screening programme tests the person every $D \ge 1$ days on the days $t \equiv \varphi \pmod D$, with phase $\varphi$ uniform on $\{0, \dots, D - 1\}$ and independent of the infection. A test on day $t$ is positive if and only if $V(t) > L$, where $L \ge 0$ is the limit of detection, and a positive test on day $t$ leads to isolation on day $t + T$, where $T \ge 0$ is the sample-to-answer turnaround time. A symptomatic person also self-isolates on day $t_s \in \mathbb{Z}$ (set $t_s = +\infty$ otherwise). Let

$$\Delta_L = \{t : V(t) > L\}, \qquad \tau_\varphi = \min\{t \in \Delta_L : t \equiv \varphi \pmod D\}, \qquad t_{\mathrm{iso}} = \min(\tau_\varphi + T,\ t_s),$$

with $\min \emptyset = +\infty$. Since $\Delta_L \subseteq \{t : t \ge t_0\}$, every nonempty set of testing days in $\Delta_L$ has a least element, so $\tau_\varphi$ and $t_{\mathrm{iso}}$ are well defined in $\mathbb{Z} \cup \{+\infty\}$. Define the fraction of infectiousness removed

$$r(\varphi; D, L, T) = \frac{\sum_{t \ge t_{\mathrm{iso}}} F(t)}{\sum_t F(t)},$$

where a sum over no days is $0$; the denominator is finite and positive, so $r \in [0, 1]$.

**Theorem.** For fixed $\varphi$, $D$, $T$ and $t_s$, $r$ is nonincreasing in the limit of detection $L$: a less sensitive test can never remove more infectiousness for the same testing days. That is, $0 \le L \le L'$ implies $r(\varphi; D, L', T) \le r(\varphi; D, L, T)$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Increasing $L$ shrinks $\Delta_L$, so the minimum $\tau_\varphi$ over a smaller set of testing days can only increase; then $t_{\mathrm{iso}}$ can only move later, and $F \ge 0$, so the removed tail can only shrink, while the denominator does not depend on $L$.

## Remarks

The source's simulation findings, beyond the statement above.

- "This analysis demonstrated that there was little difference in averting infectiousness between the two classes of test. Marked reductions in total infectiousness of the individuals were observed by testing daily or every third day, 62 to 66% reduction when testing weekly, and 45 to 47% under biweekly testing (Fig. 1C)." (Results, "Impact of repeated population screening on individuals")
- "These results demonstrate that effective screening depends largely on frequency of testing and speed of reporting and is only marginally improved by high test sensitivity." (Abstract)

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Results, "Impact of repeated population screening on individuals" (Fig. 1C), <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
