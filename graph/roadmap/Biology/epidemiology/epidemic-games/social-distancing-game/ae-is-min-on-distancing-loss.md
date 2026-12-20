# The pointwise best response, a necessary condition

Let $P$ have $b \ge 0$ and $N > 0$,
let $\beta$ be a relative risk (`IsRelativeRisk`) and $I$ an epidemic course
(`IsPrevalenceCourse`), and let $\kappa$ be a best response to $I$ (`IsBestInvestment`). Then at
almost every time $t > 0$, $\kappa(t)$ minimizes the instantaneous expected loss
$k \mapsto k + \beta(k) \Delta(t)$ (`distancingLoss`) over $k \ge 0$, where
$\Delta(t) = b (I(t) / N) (V_S(t) - V_I)$ (`valueAtStake`), $V_S$ is the value of the
susceptible state under $\kappa$ (`susceptibleValue`) and $V_I$ is the value of the infected state
(`infectedValue`).

Source's version: if $c^*$ is a subgame perfect equilibrium, then $c^*(V_S, I)$ maximizes
$-(1 + V_S) \sigma(c) I - c$ over $c \ge 0$ when the population strategy is $\bar c = c^*$
(Eq. (13)).

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (13).
