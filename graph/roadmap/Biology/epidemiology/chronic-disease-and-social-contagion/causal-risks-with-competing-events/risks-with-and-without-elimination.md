# Risks with and without elimination of a competing event

Fix finite nonnegative follow-up time $t$ and a baseline treatment assignment $a\in\{0,1\}$. Work in a finite recursive structural causal model $M$ with endogenous values in $\alpha$, treatment node $A$, outcome node $y$, and noise types $U_k$ equipped with measurable spaces. Let $\mu$ be a probability law on the product noise space; independence and finiteness of the noise types are not required. Encode treatment assignments by an injective map $b:\{0,1\}\to\alpha$. Suppose there is no loss to follow-up. Let $(T^a,J^a)$ describe the first event under assignment $a$, obtained by applying time and label readouts to the counterfactual solution of $M$ under $do(A=b(a))$ at the same noise value. The time readout takes values in $[0,\infty]$ and the label readout takes values in $\mathbb N$; on every endogenous assignment with finite event time, its mutually exclusive labels are $1$ for the target event and $2$ for the competing event. Take $T^a=\infty$ if no event occurs, so that its label then has no bearing on finite-time risks. The target-event risk without eliminating the competing event is

$$F_1^a(t)=\Pr(T^a\le t,\;J^a=1).$$

Now suppose an additional, well-defined intervention prevents the competing event throughout follow-up. In this formulation, the intervention is constant surgery $do(X_W=w)$ on a specified finite set of nodes $W$ that excludes $A$. Under either treatment assignment and at every noise value, the intervened model has no competing first event by $t$. Let $Y_t^{a,\bar d=0}$ be the binary target-event [potential outcome](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/potential-outcome.md) by time $t$ under both interventions. It is a real-valued readout of node $y$ in the treatment counterfactual of the intervened model, takes only values $0$ and $1$, and equals $1$ exactly when the target first event occurs by $t$ in that model. Assume both risk events are measurable under $\mu$. Its risk is $G_1^a(t)=\Pr(Y_t^{a,\bar d=0}=1)$. The total-effect risk difference is $F_1^1(t)-F_1^0(t)$; the controlled-direct-effect risk difference for this particular elimination intervention is $G_1^1(t)-G_1^0(t)$. Both contrast population risks, but of different counterfactual outcomes.

## Expansion

Statement prerequisites:

- [Potential outcome under an intervention](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/potential-outcome.md)

## Sources

- J. G. Young, M. J. Stensrud, E. J. Tchetgen Tchetgen and M. A. Hernán, “A causal framework for classical statistical estimands in failure-time settings with competing events,” *Statistics in Medicine* 39 (2020), 1199–1236, §§4.1–4.2, equations (5)–(8); §§5–6 distinguish censoring and identification. [Journal article](https://doi.org/10.1002/sim.8471).
