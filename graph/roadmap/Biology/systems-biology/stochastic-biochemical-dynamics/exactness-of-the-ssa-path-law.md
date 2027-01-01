# Exactness of the SSA path law

Let a chemical reaction network have its stochastic semantics as a continuous-time Markov chain on $\mathbb{N}^S$, and use ideal
independent uniform random numbers. From every non-absorbing state $x$, one step of the direct method produces a holding
time with law $\mathrm{Exp}(a_0(x))$, independent of the chosen reaction, and the reaction $j$ with probability
$\alpha_j(x)/a_0(x)$; aggregating reactions with the same successor state, the step has the jump law of the chain.
Consequently, up to the explosion time (or on every finite horizon, if the chain does not explode), the law of the
simulated path equals the path law of the chain. Null reactions affect only the jump-chain description, not the path law
of states.

## Expansion

State the holding-time and embedded jump-chain construction for a continuous-time Markov chain on a countable state space, including absorption when the exit rate is zero and the law of the piecewise-constant path before the accumulation time of jumps. Connect the reaction-firing law to that construction by summing rates over channels with the same distinct successor and showing that discarding firings that leave the state unchanged preserves the state path law. Use the resulting state-jump law to justify equality of the simulated and CTMC path laws up to explosion, and on each finite horizon in the nonexplosive case.

## Depends on


- [Gillespie direct method (stochastic simulation algorithm)](gillespie-direct-method.md)
- [Stochastic mass-action propensity](../stochastic-mass-action-metabolic-control-and-flu/propensity.md)
- [State after one reaction firing](../stochastic-mass-action-metabolic-control-and-flu/fire.md)
- [Gillespie propensities and the mass-action Markov chain of a reaction network](remaining-clauses-of-stochastic-chemical-reaction-networks.md)

## Related topics

- [Jump matrix of a rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)

## Proof depends on

- [Joint density of the next reaction time and channel](next-reaction-joint-density.md)

## Sources

- Exact Stochastic Simulation of Coupled Chemical Reactions — D. T. Gillespie, J. Phys. Chem. 81(25):2340-2361, 1977, Sec. III, eqs. (15), (18) and (21). <https://www.cl.cam.ac.uk/teaching/2425/Bioinfo/papers/DanielGillespie1.pdf>
- Stochastic Simulation: Lecture 9 (chemical kinetics) — M. Giles, University of Oxford, SSA is an exact simulation algorithm. <https://people.maths.ox.ac.uk/gilesm/mc/stoch_sim/lec9.pdf>
