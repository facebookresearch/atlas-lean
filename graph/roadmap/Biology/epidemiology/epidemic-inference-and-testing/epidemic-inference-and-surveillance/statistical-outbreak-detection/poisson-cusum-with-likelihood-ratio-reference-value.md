# Poisson CUSUM with a likelihood-ratio reference value

**Count CUSUM.** Let $y_1,y_2,\ldots$ be any sequence of nonnegative integer counts. With a real reference value $k$ and a real threshold $h>0$, the one-sided cumulative-sum statistic is

$$C_0 = 0, \qquad C_i = \max\big(0,\ C_{i-1} + y_i - k\big), \quad i \ge 1,$$

and its alarm time is the least $i\ge1$ with $C_i>h$, or $\infty$ if $C_i\le h$ for every $i\ge1$.

**Likelihood ratio.** Let $P_0,P_1$ be the Poisson laws with real means $0<\mu_0<\mu_1$, and let $f(y;\mu)$ be the probability of count $y$ under mean $\mu$. The two laws are mutually absolutely continuous and $a=\log(\mu_1/\mu_0)>0$. For every count $y$, the log Radon–Nikodym derivative of $P_1$ with respect to $P_0$ at $y$ equals

$$\log\frac{f(y;\mu_1)}{f(y;\mu_0)} = y \log\frac{\mu_1}{\mu_0} - (\mu_1 - \mu_0).$$

Thus Page's log-likelihood-ratio CUSUM, starting at $W_0=0$ and adding the log-likelihood increment at each step before resetting negative values to zero, satisfies $W_i=aC_i$ at every index for

$$k = \frac{\mu_1 - \mu_0}{\log \mu_1 - \log \mu_0},$$

and its alarm time at the strict threshold $a h$ agrees with the count-CUSUM alarm time at the strict threshold $h$, including $\infty$ when neither threshold is crossed. This $k$ satisfies $\mu_0 < k < \mu_1$ (it is the logarithmic mean of $\mu_0$ and $\mu_1$).

**Exponentially weighted alternative.** The EWMA statistic $z_0 = 0$, $z_i = \gamma y_i + (1 - \gamma) z_{i-1}$ with forgetting factor $\gamma \in (0,1]$ is $z_i = \sum_{j=1}^{i} \gamma (1 - \gamma)^{i-j} y_j$; the alarm time is the least $i\ge1$ with $z_i>h$, or $\infty$ if $z_i\le h$ for every $i\ge1$. These identities are pointwise for every count sequence; no assumption of independent observations or of sampling from either Poisson law is needed.

## Sources

- Siettos CI, Russo L, "Mathematical modeling of infectious disease dynamics" (2013), section "Statistical-Based Methods for Epidemic Surveillance", statistical process control methods (CUSUM with likelihood-ratio reference value and the Poisson case; EWMA), <https://doi.org/10.4161/viru.24041>, PMCID PMC3710332. It supplies the chart recursions, alarm rules and Poisson reference value. The strict bounds on $k$, log-ratio identity, mutual absolute continuity, exact rescaling and EWMA closed form are derived in the Lean theorem.
- E. S. Page, "Continuous inspection schemes", Biometrika 41 (1954) 100–115, <https://doi.org/10.2307/2333009>.
