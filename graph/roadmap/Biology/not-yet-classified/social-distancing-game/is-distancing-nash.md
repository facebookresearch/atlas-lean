# Nash equilibrium of the social distancing game

For parameters $P$ and a relative risk
$\beta$, a feedback strategy $\kappa^\star : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
the daily investment as a function of the numbers $S$ and $I$ of susceptible and infected people,
is a Nash equilibrium along $(S, I, R)$ when $(S, I, R)$ is the epidemic under the population
investment $\bar\kappa(t) = \kappa^\star(S(t), I(t))$ (`IsDistancingEpidemic`) and
$t \mapsto \kappa^\star(S(t), I(t))$ is a best response to the prevalence $I$
(`IsBestInvestment`).

## Sources

- introduced here, for the Nash equilibria of T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", which are stated there as strategies $c^*$ with $V_S(0; c, c^*) \le V_S(0; c^*, c^*)$ for every alternative strategy $c$, represented in feedback form.
