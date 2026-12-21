# Recent infection and reinfection under partial protection

Work in the setting of the [cumulative hazard model](cumulative-hazard-model-of-infection-prevalence-by-age.md): a hazard $\lambda(u) \ge 0$, locally integrable, with cumulative hazard $H(s,t) = \int_s^t \lambda$, infection lifelong, and $P(a,T) = 1 - e^{-H(T-a,\,T)}$. Fix a look-back window $w$ and an age $a$ with $0 < w \le a$, a time $T$, the **protection against reinfection** $\rho \in [0,1]$ and a real $\kappa$. Let $\tau$, $\sigma$ and $X$ be real random variables on a probability space, with $\tau$ independent of $\sigma$ and of $X$, such that:

- $\tau$, the time of first infection of a person of age $a$ at time $T$, has hazard $\lambda$ from birth: $\Pr(\tau \le t) = \int_{T-a}^{t} \lambda(u)\Pr(\tau > u)\,du$ for $t \in [T-a, T]$;
- $\sigma$, the time of the first reinfection after $T-w$, has the reduced hazard $(1-\rho)\lambda$ on the window: $\Pr(\sigma \le t) = \int_{T-w}^{t} (1-\rho)\lambda(u)\Pr(\sigma > u)\,du$ for $t \in [T-w, T]$;
- $X$, the time at which a person infected by $T$ develops disease, has constant hazard $\kappa$ from $T$: $\Pr(X \le t) = \int_{T}^{t} \kappa\Pr(X > u)\,du$ for $t \ge T$.

Write $P_{\mathrm{first}} = \Pr(T-w < \tau \le T)$ for the probability of a first infection within the last $w$ years, and $P_{\mathrm{recent}} = \Pr\big(T-w < \tau \le T \text{ or } (\tau \le T-w \text{ and } \sigma \le T)\big)$ for the probability of an infection or a reinfection within them.

**Proposition.**

1. The probability of a first infection within the last $w$ years is

    $$P_{\mathrm{first}} = e^{-H(T-a,\,T-w)}\Big(1 - e^{-H(T-w,\,T)}\Big).$$

2. The probability of being infected or reinfected within the last $w$ years is

    $$P_{\mathrm{recent}} = P_{\mathrm{first}} + \Big(1 - e^{-H(T-a,\,T-w)}\Big)\Big(1 - e^{-(1-\rho)H(T-w,\,T)}\Big).$$

3. $P_{\mathrm{first}} \le P_{\mathrm{recent}} \le 1 - e^{-H(T-w,T)}$; the left equality holds when $\rho = 1$ and the right one when $\rho = 0$.
4. With no infection after $T$, the latent pool at a time $t > T$ is the event that $\tau \le T$ and $X > t$. The disease incidence it produces at $t$, the derivative at $t$ of $s \mapsto \Pr(\tau \le T \text{ and } X \le s)$, is $\kappa\,\Pr(\tau \le T \text{ and } X > t)$: $\kappa$ times the prevalence of latent infection at $t$.

## Sources

- R. M. G. J. Houben and P. J. Dodd, "The global burden of latent tuberculosis infection: a re-estimation using mathematical modelling", PLoS Medicine 13 (2016) e1002152, Methods (recent infection, protection against reinfection, remote activation) and Results ("Recent Infection and Isoniazid Resistance", "Current Burden of LTBI and End TB Strategy Targets"), <https://doi.org/10.1371/journal.pmed.1002152>, PMCID PMC5079585. Parts 2 to 4 are derived; the source computes infection or reinfection within the window differently (S1 Text, p. 10).
