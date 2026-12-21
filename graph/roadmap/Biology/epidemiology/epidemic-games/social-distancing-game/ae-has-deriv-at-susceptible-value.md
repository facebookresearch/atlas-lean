# The adjoint equation of the susceptible state

Let $P$ have $b \ge 0$ and $N > 0$, let
$\beta$ be a relative risk (`IsRelativeRisk`), $I$ an epidemic course (`IsPrevalenceCourse`) and
$\kappa$ an admissible investment (`IsAdmissibleInvestment`). Then at almost every time $t > 0$
the value $V_S$ of the susceptible state (`susceptibleValue`) is differentiable with
$-V_S'(t) = -\kappa(t) + b \beta(\kappa(t)) (I(t) / N) (V_I - V_S(t))$, where $V_I$ is the value
of the infected state (`infectedValue`).

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", Eq. (10a), with the discount rate $h = 0$.
