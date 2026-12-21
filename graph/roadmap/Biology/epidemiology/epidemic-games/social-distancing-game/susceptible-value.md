# Value of the susceptible state

For parameters $P$, a relative risk $\beta$,
a prevalence $I$ and an investment $\kappa$, the value
$V_S(t) = \int_{s > t} \exp(-\int_t^s b \beta(\kappa(r)) I(r) / N \, dr) \, u(s) \, ds$,
where $u$ is the payoff rate of the susceptible state (`susceptiblePayoffRate`), with $x / 0$ read
as $0$ and the integral of a function that is not integrable read as $0$.

## Sources

- introduced here, for the expected present value $V_S$ of the susceptible state of T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", Eqs. (9)–(12d), which is stated there as the solution of the adjoint equations over an infinite horizon with $V_S(\infty) = 0$ when there is no discounting.
