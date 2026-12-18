# Foo-Michor theorem on evolution of resistance under continuous and pulsed targeted therapy

For sensitive and resistant cells under targeted therapy with pharmacokinetics, the probability of resistance is an explicit functional of the dosing schedule, and among equally toxic schedules high-dose pulses can beat continuous low-dose therapy.

Let sensitive and resistant cells evolve as a two-type branching process with drug-concentration-dependent birth and death rates $b_s(c), d_s(c), b_r(c), d_r(c)$, mutation to resistance with probability $u$ per sensitive division, and drug concentration $c(t)$ given by a pharmacokinetic profile of the dosing schedule (continuous or pulsed) as in the source; schedules are compared at equal cumulative dose and toxicity.

**Theorem (Foo–Michor 2009).** Under the hypotheses above the probability that resistance emerges during treatment on $[0, T]$ is, to leading order in small $u$,

$$
P_{\mathrm{res}} = 1 - \exp\left( -u\int_0^T b_s(c(t))\,X_s(t)\,\pi_r(t)\,dt \right) ,
$$

where $X_s(t)$ is the expected sensitive population and $\pi_r(t)$ the survival probability of a resistant lineage founded at time $t$; minimizing this functional over admissible schedules yields the optimal schedule, and when resistant cells grow slowly, high-dose pulsed administration gives lower resistance probability than continuous low-dose therapy.

## Depends on

None.

## Proof depends on

- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)
- [Kendall's extinction probability for the birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Time-inhomogeneous branching process with pharmacokinetic dosing
2. Poisson approximation for successful resistant lineages and survival probabilities
3. Optimization over pulsed and continuous schedules under toxicity constraints

## Sources

- [J. Foo and F. Michor, *Evolution of Resistance to Targeted Anti-Cancer Therapies during Continuous and Pulsed Administration Strategies*, PLoS Comput. Biol. 5 (2009), e1000557](https://doi.org/10.1371/journal.pcbi.1000557)
