# SIRD model with time-distributed recovery and death rates

In a closed population of size $N > 0$, let $S, I, R, D$ be the numbers of susceptible, infected, recovered and dead individuals, $\beta$ the transmission rate and $J(t) = \beta(t) S(t) I(t)/N$ the incidence. Let $r(s), d(s) \ge 0$, for $s \ge 0$, be the recovery and death rates at time $s$ since infection, integrable on $[0, \infty)$ with $\int_0^\infty (r + d)\,ds \le 1$: at most the whole of an infection cohort recovers or dies. With $I_0 > 0$ initial cases, $(S, I, R, D)$ is a *solution* of the model if, at every time $t > 0$,

$$\frac{dS}{dt} = -J(t), \quad \frac{dI}{dt} = J(t) - \int_0^t \bigl(r(t-\eta) + d(t-\eta)\bigr) J(\eta)\, d\eta, \quad \frac{dR}{dt} = \int_0^t r(t-\eta) J(\eta)\, d\eta, \quad \frac{dD}{dt} = \int_0^t d(t-\eta) J(\eta)\, d\eta,$$

the four functions are continuous from the right at $0$, and $S(0) = N - I_0$, $I(0) = I_0$ and $R(0) = D(0) = 0$. The integrals start at $0$ because there is no incidence before time $0$.

## Related topics

- [Positivity in the SIRD model with time-distributed recovery and death rates](../positivity.md): for a nonnegative continuous transmission rate and $I_0 \le N$, every solution has $S, R, D \ge 0$ and $I > 0$ at every time $t \ge 0$.
- [SIRD model with time-distributed recovery and death rates: fixed disease duration](../has-deriv-at-of-step-kernel.md): for rates constant up to a disease duration $\tau$ and zero afterwards, recoveries and deaths at times $t \ge \tau$ come from the incidence of the last $\tau$ time units.
- [Transmission rate in the SIRD model with time-distributed recovery and death rates](../transmission-rate-eq.md): for a continuous transmission rate, $\beta(t) = N J(t)/\bigl(I(t)\,(S(0) - \int_0^t J)\bigr)$ whenever $I(t) \ne 0$ and $S(t) \ne 0$, whatever the kernels $r$ and $d$.

## Sources

- S. Ghosh, V. Volpert, M. Banerjee, "An epidemic model with time-distributed recovery and death rates", *Bulletin of Mathematical Biology* (2022), Section 2 (Eqs. (1)–(10): model, positiveness of solutions, reduction to the SIR model; the model is (2a)–(2d) of Section 2.1, with $S(0) = N$ where the statement above has $S(0) = N - I_0$), Section 4 (comparison with the SIR model) and Section 6 (Theorem 1, Eq. (12)), <https://doi.org/10.1007/s11538-022-01028-0> (PMC9243747).
