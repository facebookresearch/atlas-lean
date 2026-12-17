# Murphy three-term Brier score decomposition for weather forecast verification

When binary-event probability forecasts take finitely many values $y_k$, the Brier score splits exactly as $\mathrm{BS} = \mathrm{REL} - \mathrm{RES} + \mathrm{UNC}$: reliability, resolution and the uncertainty $\bar o(1 - \bar o)$, all nonnegative, so that $\mathrm{BSS} = (\mathrm{RES} - \mathrm{REL})/\mathrm{UNC}$ when $0 < \bar o < 1$.

**Setting.** A verification sample has $N \ge 1$ pairs $(f_t, o_t)$, $t = 1, \dots, N$, where $o_t \in \{0, 1\}$ records whether the event occurred and the forecast probability $f_t$ takes one of the distinct values $y_1, \dots, y_K \in [0, 1]$. Let $N_k = \#\{t : f_t = y_k\}$, keeping only values with $N_k \ge 1$, so $\sum_k N_k = N$. Define the conditional and overall observed frequencies

$$
\bar o_k = \frac{1}{N_k}\sum_{t:\,f_t = y_k} o_t, \qquad \bar o = \frac{1}{N}\sum_{t=1}^{N} o_t = \frac{1}{N}\sum_{k} N_k \bar o_k ,
$$

and the Brier score $\mathrm{BS} = \frac{1}{N}\sum_{t}(f_t - o_t)^2$.

**Theorem.** With

$$
\mathrm{REL} = \frac{1}{N}\sum_{k} N_k\,(y_k - \bar o_k)^2, \qquad \mathrm{RES} = \frac{1}{N}\sum_{k} N_k\,(\bar o_k - \bar o)^2, \qquad \mathrm{UNC} = \bar o\,(1 - \bar o),
$$

the identity $\mathrm{BS} = \mathrm{REL} - \mathrm{RES} + \mathrm{UNC}$ holds exactly for every sample, including $N = 1$. All three terms are nonnegative, $\mathrm{UNC} \le 1/4$, and $\mathrm{RES} \le \mathrm{UNC}$. The constant forecast $\bar o$ has Brier score $\mathrm{UNC}$, so when $0 < \bar o < 1$ the Brier skill score relative to the sample climatology is

$$
\mathrm{BSS} = 1 - \frac{\mathrm{BS}}{\mathrm{UNC}} = \frac{\mathrm{RES} - \mathrm{REL}}{\mathrm{UNC}} .
$$

**Proof.** Within the group $f_t = y_k$, write $y_k - o_t = (y_k - \bar o_k) + (\bar o_k - o_t)$ and expand the square; the cross term vanishes because $\sum_{t:\,f_t = y_k}(o_t - \bar o_k) = 0$, leaving $N_k (y_k - \bar o_k)^2 + \sum (o_t - \bar o_k)^2$. Since $o_t^2 = o_t$, $\sum (o_t - \bar o_k)^2 = N_k \bar o_k (1 - \bar o_k)$. Summing over $k$, $\sum_k N_k \bar o_k (1 - \bar o_k) = N\bar o - \sum_k N_k \bar o_k^2$, while expanding $N\,\mathrm{UNC} - N\,\mathrm{RES}$ with $\sum_k N_k \bar o_k = N\bar o$ gives the same quantity. The bound $\mathrm{RES} \le \mathrm{UNC}$ follows because $\mathrm{UNC} - \mathrm{RES} = \frac1N\sum_k N_k \bar o_k(1 - \bar o_k) \ge 0$.

**Boundary cases.** If every outcome is the same, $\mathrm{UNC} = 0$ and $\mathrm{BSS}$ is undefined. A forecast is perfectly reliable when $y_k = \bar o_k$ for all $k$. If raw forecasts $f_t$ are assigned to bins with representative values $c_k$, the decomposition applies to the rounded forecasts $c_k$; the raw score minus the rounded score is the mean of $(f_t - c_k)^2 + 2(f_t - c_k)(c_k - o_t)$ over the sample, which can be of either sign (for $o_t = 0$, $f_t = 0.2$, $c_k = 0.5$ the term is $0.04 - 0.25 = -0.21$). The population analogue, conditioning on the issued forecast, is the [conditional Brier risk identity](../../../../ComputerScience/machine-learning/distribution-shift-and-robustness/conditional-brier-risk.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. H. Murphy, A New Vector Partition of the Probability Score, J. Appl. Meteor. 12 (1973), 595–600, [DOI:10.1175/1520-0450(1973)012<0595:ANVPOT>2.0.CO;2](https://doi.org/10.1175/1520-0450%281973%29012%3C0595:ANVPOT%3E2.0.CO;2)
- D. S. Wilks, Statistical Methods in the Atmospheric Sciences, 4th ed., Elsevier (2019), Section 9.4, [DOI:10.1016/C2017-0-03921-6](https://doi.org/10.1016/C2017-0-03921-6)
