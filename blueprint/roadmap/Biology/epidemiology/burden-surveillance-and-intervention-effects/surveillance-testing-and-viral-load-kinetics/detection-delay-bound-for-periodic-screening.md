# Detection-delay bound for periodic screening

This page asks when a person tested every few days on a fixed schedule is first detected, compared with the first day their viral load becomes detectable, whatever day of the cycle their tests fall on.

Fix one infected person with daily viral loads $V(t)$, $t \in \mathbb{Z}$. A screening programme tests the person every $D \ge 1$ days on the days $t \equiv \varphi \pmod D$, with phase $\varphi \in \{0, \dots, D - 1\}$. A test on day $t$ is positive if and only if $V(t) > L$, the limit of detection. Let

$$\Delta_L = \{t : V(t) > L\}, \qquad \tau_\varphi = \min\{t \in \Delta_L : t \equiv \varphi \pmod D\},$$

with $\min \emptyset = +\infty$, so that $\tau_\varphi$ is the first day of a positive test. A phase $\varphi$ detects when $\tau_\varphi < +\infty$, and daily testing means $D = 1$.

**Lemma.** If $\Delta_L$ contains $D$ consecutive days starting at $t_d = \min \Delta_L$, then every phase detects and $\tau_\varphi \le t_d + D - 1$; with daily testing, $\tau_\varphi = t_d$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Any $D$ consecutive integers contain exactly one day in each residue class modulo $D$, which gives the detection-delay bound.

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Materials and Methods, "Testing, isolation, and sample-to-answer turnaround times", <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
