# A Nash equilibrium satisfies the maximum principle

Let $P$ have $b \ge 0$ and $N > 0$,
let $\beta$ be a relative risk (`IsRelativeRisk`), and let the feedback strategy $\kappa^\star$
be a Nash equilibrium along $(S, I, R)$ (`IsDistancingNash`) whose prevalence $I$ is an epidemic
course (`IsPrevalenceCourse`). Then at almost every time $t > 0$, $\kappa^\star(S(t), I(t))$
minimizes $k \mapsto k + \beta(k) \Delta(t)$ (`distancingLoss`) over $k \ge 0$, where
$\Delta(t) = b (I(t) / N) (V_S(t) - V_I)$ (`valueAtStake`), with $V_S$ the value of the
susceptible state (`susceptibleValue`) for the investment $t \mapsto \kappa^\star(S(t), I(t))$ and
$V_I$ the value of the infected state (`infectedValue`).

Source's version: if $c^*$ is a subgame perfect equilibrium, then $c^*(V_S, I)$ maximizes
$-(1 + V_S) \sigma(c) I - c$ over $c \ge 0$ when the population strategy is $\bar c = c^*$
(Eq. (13)).

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (13).
