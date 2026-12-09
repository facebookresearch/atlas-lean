# R under screening is a ratio of expectations

This page asks how the reproduction number of an epidemic under a periodic screening programme relates to the reproduction number when infected people isolate only because of symptoms.

Infected individuals are drawn independently from a common distribution. A generic infected individual is infected on day $t_0 \in \mathbb{Z}$ and has daily viral loads $V(t) \ge 0$ and nonnegative daily infectiousness $F(t)$, $t \in \mathbb{Z}$, with $V(t) = F(t) = 0$ for every $t < t_0$. A screening programme tests the individual every $D \ge 1$ days on the days $t \equiv \varphi \pmod D$, with phase $\varphi$ uniform on $\{0, \dots, D - 1\}$ and independent of the infection. A test on day $t$ is positive if and only if $V(t) > L$, the limit of detection, and a positive test on day $t$ leads to isolation on day $t + T$, where $T \ge 0$ is the sample-to-answer turnaround time. A symptomatic individual also self-isolates on day $t_s$ (set $t_s = +\infty$ otherwise). Let

$$\Delta_L = \{t : V(t) > L\}, \qquad \tau_\varphi = \min\{t \in \Delta_L : t \equiv \varphi \pmod D\}, \qquad t_{\mathrm{iso}} = \min(\tau_\varphi + T,\ t_s),$$

with $\min \emptyset = +\infty$; since $\Delta_L$ contains no day before $t_0$, these minima exist, and $t_{\mathrm{iso}}$ is the day the individual isolates. $\mathbb{E}$ denotes expectation over the random individual $(V, F, t_s)$ and its phase $\varphi$, and we assume $\mathbb{E}\big[\sum_t F(t)\big] < \infty$ and $\mathbb{E}\big[\sum_{t < t_s} F(t)\big] > 0$. The infectiousness emitted before isolation on day $u$ is $\sum_{t < u} F(t)$. The reproduction number is the expected number of secondary infections caused by one infected individual: $R$ is its value under screening together with symptom-driven self-isolation, so that the individual isolates on day $t_{\mathrm{iso}}$, and $R_{\mathrm{sym}}$ is its value with symptom-driven self-isolation only, so that the individual isolates on day $t_s$. An individual's expected number of secondary infections is proportional to the infectiousness emitted before isolation when there is one constant $c > 0$, the same with and without screening, such that an individual isolating on day $u$ has expected number of secondary infections $c \sum_{t < u} F(t)$.

**Theorem.** In a population of independent infected individuals whose expected number of secondary infections is proportional to the infectiousness emitted before isolation, the reproduction number under screening is

$$R = R_{\mathrm{sym}} \cdot \frac{\mathbb{E}\big[\sum_{t < t_{\mathrm{iso}}} F(t)\big]}{\mathbb{E}\big[\sum_{t < t_s} F(t)\big]},$$

where $R_{\mathrm{sym}}$ is the reproduction number with symptom-driven self-isolation only and expectations are over individuals and phases; it is a ratio of expectations, not the mean of individual ratios.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

With constant of proportionality $c > 0$, averaging expected offspring over individuals and phases gives $R = c\,\mathbb{E}\big[\sum_{t < t_{\mathrm{iso}}} F(t)\big]$ and $R_{\mathrm{sym}} = c\,\mathbb{E}\big[\sum_{t < t_s} F(t)\big]$; both expectations are finite and the second is positive, so dividing eliminates $c$ and gives the ratio.

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Materials and Methods, "Calibration to achieve targeted R0 and estimation of R", <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
