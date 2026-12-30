# Model of the optimal timing of an irreversible emission reduction

The model has a
discount rate $r$, a drift $\alpha < r$ and a volatility $\sigma_1 \ge 0$ of the stochastic shift
$\theta$ in the social cost of the pollutant, a natural decay rate $\delta \ge 0$, an emission
coefficient $\beta$ and a volatility $\sigma_2 \ge 0$ of the pollutant stock $M$, emissions
$E_0 \ge 0$ before a policy is adopted, and a cost coefficient $k > 0$, the sunk cost of adoption
being $K = k E_0$.

## Remarks

The source's claims beyond the statement above. In Section 3, equations (28) and (29) (p. 1689), the cost shift follows a geometric Brownian motion, and the stock has drift $\beta E - \delta M$ at emission rate $E$. The planner chooses when to cut emissions from $E_0$ to zero; see [Optimal timing of an irreversible emission cut](README.md#idea) for the objective.

The definition of [Bellman system of the adoption problem](bellman-system-of-adoption-problem.md) imposes conditions on candidate functions. It does not assert that the value functions of the stopping problem satisfy them.

## Sources

- introduced here, for the model of R. S. Pindyck, "Optimal timing problems in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697 (the version read: the published version on the author's site): Section 2, equation (3) (p. 1680), and Section 3, equations (28) and (29) (p. 1689), which is stated there with the dynamics $d\theta = \alpha\theta\, dt + \sigma_1\theta\, dz_1$ and $dM = (\beta E - \delta M)\, dt + \sigma_2\, dz_2$ for the emission rate $E$ and independent standard Brownian motions $z_1$ and $z_2$, with the objective (3) of a planner who chooses the time of adoption, and with nonnegative emissions, which adoption cuts from $E_0$ to a level $E_1$ with $0 \le E_1 \le E_0$ in Section 2 (p. 1680) and to zero in Section 3 (p. 1689), negative emissions not being possible (footnote 9, p. 1688).
