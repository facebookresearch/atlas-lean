# Risks with and without elimination of a competing event

Fix follow-up time $t$ and a baseline treatment assignment $a\in\{0,1\}$. Suppose there is no loss to follow-up. Let $(T^a,J^a)$ describe the first event under assignment $a$, with mutually exclusive labels $J^a=1$ for the target event and $J^a=2$ for the competing event. Take $T^a=\infty$ if no event occurs, so that its label then has no bearing on finite-time risks. The target-event risk without eliminating the competing event is

$$F_1^a(t)=\Pr(T^a\le t,\;J^a=1).$$

Now suppose an additional, well-defined intervention prevents the competing event throughout follow-up. Let $Y_t^{a,\bar d=0}$ be the binary target-event [potential outcome](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/potential-outcome.md) by time $t$ under both interventions. Its risk is $G_1^a(t)=\Pr(Y_t^{a,\bar d=0}=1)$. The total-effect risk difference is $F_1^1(t)-F_1^0(t)$; the controlled-direct-effect risk difference for this particular elimination intervention is $G_1^1(t)-G_1^0(t)$. Both contrast population risks, but of different counterfactual outcomes. Merely censoring records at competing events does not define the elimination intervention or identify its effect.

## Depends on

- [Potential outcome under an intervention](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/potential-outcome.md)

## Sources

- J. G. Young, M. J. Stensrud, E. J. Tchetgen Tchetgen and M. A. Hernán, “A causal framework for classical statistical estimands in failure-time settings with competing events,” *Statistics in Medicine* 39 (2020), 1199–1236, §§4.1–4.2, equations (5)–(8); §§5–6 distinguish censoring and identification. [Journal article](https://doi.org/10.1002/sim.8471).
