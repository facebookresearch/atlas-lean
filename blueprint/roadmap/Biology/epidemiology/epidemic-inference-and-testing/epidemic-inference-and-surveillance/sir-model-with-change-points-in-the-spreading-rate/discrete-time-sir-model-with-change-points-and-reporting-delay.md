# Discrete-time SIR model with change points and a reporting delay

Time is measured in days. An **input** consists of a number $n$ of change points, a population $N > 0$, initial counts $S_0, I_0, R_0 \ge 0$ with $S_0 + I_0 + R_0 = N$, spreading rates $\lambda_0, \dots, \lambda_n > 0$, change-point times $t_1 < \dots < t_n$, ramp durations $\Delta t_1, \dots, \Delta t_n > 0$, a recovery rate $\mu > 0$, a reporting delay $D \ge 0$, a noise scale $\sigma > 0$, a weekly amplitude $f_w \in [0, 1]$ and a weekly phase $\Phi_w$. With $\mathrm{ramp}(c, \Delta, t) = \max(0, \min(1, (t - (c - \Delta/2))/\Delta))$, the joined spreading rate is

$$\lambda(t) = \lambda_0 + \sum_{i=1}^{n} (\lambda_i - \lambda_{i-1})\, \mathrm{ramp}(t_i, \Delta t_i, t),$$

so each change moves the rate linearly over a window of length $\Delta t_i$ centred at $t_i$, and changes whose windows overlap are added; the input requires $\lambda(t) > 0$ for every $t$.

**Dynamics.** The counts start at $(S_0, I_0, R_0)$ and follow the one-day forward Euler updates, with the rate read at the left endpoint: the new incidence on day $k + 1$ is $I^{\mathrm{new}}_{k+1} = \lambda(k)\, S_k I_k / N$, the removals are $\mu I_k$, and

$$S_{k+1} = S_k - I^{\mathrm{new}}_{k+1}, \qquad R_{k+1} = R_k + \mu I_k, \qquad I_{k+1} = I_k + I^{\mathrm{new}}_{k+1} - \mu I_k,$$

so $S_k + I_k + R_k = N$ for every $k$. Base functions solve the continuous SIR system with rate $\lambda_0$, recovery rate $\mu$ and population $N$ for $t \ge 0$ from the same initial counts.

**Reporting.** The incidence is extended to real times by linear interpolation between days, held constant at the day-1 value before day 1. The unmodulated report at time $t$ is that interpolated incidence at $t - D$, and the report is $C(t) = (1 - f(t))$ times it, with

$$f(t) = (1 - f_w)\left(1 - \left|\sin\!\left(\tfrac{\pi}{7} t - \tfrac{1}{2}\Phi_w\right)\right|\right).$$

**Observation model.** At every time $t > D$ with $C(t) > 0$, the report law is Student's $t$ law with four degrees of freedom, location $C(t)$ and scale $\sigma \sqrt{C(t)}$: it has density $\frac{3}{8s}\left(1 + \frac{((x - C(t))/s)^2}{4}\right)^{-5/2}$ with $s = \sigma\sqrt{C(t)}$, and variance $2\sigma^2 C(t)$. For a window of $m$ observations on the days $\mathrm{start} + 1, \dots, \mathrm{start} + m$ with $\mathrm{start} + 1 > D$ and positive reports on those days, the observations have the product of these laws, their coordinates are independent, and their joint density is the product of the report densities. For a probability prior on parameters under which almost every parameter satisfies these window conditions, with a measurable likelihood and evidence $\int (\text{likelihood})\, d(\text{prior}) \in (0, \infty)$, the posterior is the prior with density likelihood divided by evidence.

Properties:

- with no change point, every $f$ with $f(0) = I_0$ and $f'(t) = (\lambda_0 - \mu) f(t)$ for $t \ge 0$ equals $I_0 e^{(\lambda_0 - \mu) t}$ for $t \ge 0$, and when $I_0 > 0$ its derivative at such $t$ is positive exactly when $\mu < \lambda_0$ and negative exactly when $\lambda_0 < \mu$;
- for two inputs with equal population, initial counts, recovery rate and delay $D$ whose joined rates agree on every day $k < \mathrm{cutoff}$, the unmodulated reports agree at every $t$ with $D < t < \mathrm{cutoff} + D$, and so do the reports when the weekly amplitudes and phases also agree;
- if from day $\mathrm{cutoff}$ on $\lambda(k) < \mu$ and $0 \le S_k \le N$, $0 < I_k$, then $I_{k+1} < I_k$ for every $k \ge \mathrm{cutoff}$;
- if from day $\mathrm{cutoff}$ on $\lambda(k) < \mu$ and $\lambda(k + 1) \le \lambda(k)$, and $0 < S_k$, $0 < I_k$, $0 \le R_k$, then the incidence decreases strictly from day $\mathrm{cutoff}$ on and the unmodulated reports decrease strictly on $[\mathrm{cutoff} + 1 + D, \infty)$;
- some input with one change point, $\lambda(t) > \mu$ at all times, and a ramp of duration below 1 that is 0 on some day $k$ and 1 on day $k + 1$ has $0 < S_j$, $0 < I_j$, $0 \le R_j$ for $j \le k + 3$ and a new incidence on day $k + 2$ below those on days $k + 1$ and $k + 3$.

## Remarks

The source's claims beyond the statement above. Dehning et al. (2020), caption of Fig. 2C: "For all ramps that are centered around the same day, the resulting case numbers are fairly similar". Materials and Methods, "MCMC sampling details": "We chose the Student’s t distribution because it resembles a Gaussian distribution around the mean but features heavy tails, which make the MCMC more robust with respect to outliers".

## Expansion

The discrete update is the forward Euler step of the SIR system with $\Delta t = 1$ day; the only data-facing quantities are the delayed new infections $C_t$, which is why the delay $D$ and the change-point times $t_i$ are partially confounded and must be estimated jointly. Posterior sampling uses gradient-based Markov chain Monte Carlo (No-U-Turn sampling) initialized by variational inference, with convergence checked by the rank-normalized $\hat R < 1.05$; forecasts are obtained by continuing the recursion from every posterior sample under each intervention scenario.

## Sources

- J. Dehning, J. Zierenberg, F. P. Spitzner, M. Wibral, J. P. Neto, M. Wilczek and V. Priesemann, "Inferring change points in the spread of COVID-19 reveals the effectiveness of interventions", Science 369 (2020), eabb9789, Materials and Methods, Eqs. (1)–(5) and the likelihood specification, <https://doi.org/10.1126/science.abb9789> (PMC7239331).
