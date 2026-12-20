# Optimal timing of an irreversible emission cut

When the social cost of a non-decaying pollutant follows a geometric Brownian motion and its stock an arithmetic Brownian motion, the two Bellman equations of the adoption problem have explicit solutions, those of the no-adopt region subject to a characteristic equation.

## Idea

The motivation is the tension between a sunk policy cost, which favors waiting, and the irreversibility of environmental damage, which favors acting early. The explicit solutions are the building blocks of a candidate adoption threshold.

In continuous time, let $M_t$ be the pollutant stock, $\theta_t$ the shift in its social cost, and $B(\theta_t, M_t)$ the [Flow of social benefit](flow-of-social-benefit-from-pollutant-stock.md). At the adoption time $\tilde T$ emissions fall permanently from $E_0$ to zero at a sunk cost $K = kE_0$. With discount rate $r$, the planner chooses $\tilde T$ to maximize

$$
W = \mathbb{E}_0\int_0^\infty B(\theta_t, M_t) e^{-rt}\, dt - \mathbb{E}_0\, K e^{-r\tilde T}.
$$

Here $\mathbb{E}_0$ denotes expectation at time zero. The explicit solutions concern the Bellman equations; they do not identify the value functions of this stopping problem.

## Statements

- [Bellman solutions for adopting emission reduction when the pollutant does not decay](candidate-adoption-threshold-without-pollutant-decay.md)
- [Model of the optimal timing of an irreversible emission reduction](emission-reduction-timing-model.md)
- [Flow of social benefit](flow-of-social-benefit-from-pollutant-stock.md)
- [Bellman equation before adoption](bellman-equation-before-adoption.md)
- [Bellman equation after adoption](bellman-equation-after-adoption.md)
- [Bellman system of the adoption problem](bellman-system-of-adoption-problem.md)

## Sources

- R. S. Pindyck, ["Optimal timing problems in environmental economics"](https://www.mit.edu/~rpindyck/Papers/Optimal_Timing.pdf), *Journal of Economic Dynamics and Control* 26(9–10):1677–1697, 2002. The objective is Section 2, equation (3) and the explanation on pp. 1680–1681, with the cut to zero and $K = kE_0$ of Section 3 (p. 1689). The dynamics, benefit and Bellman system are in Section 3, equations (28)–(37), pp. 1689–1690.
