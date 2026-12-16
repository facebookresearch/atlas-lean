# Metapopulation SIRD Thompson-sampling allocation

The expected unweighted sum of controlled
susceptible fractions is affine with coefficients `loss`, as in the source's displayed objective.
Its minimization is equivalent to fractional knapsack. At every period, the history-conditioned
policy is a Markov kernel with independent Beta draws, greedy sampled allocation, and
Bernoulli feedback. Greedy allocation minimizes the sampled objective and preserves the rolling
caps; success and failure parameters increase only for the corresponding observed outcomes.

The parameters are admissible: at least one region, positive populations and costs, positive total
outflow and inflow in every region, nonnegative transmission and removal rates, mortality fractions
in [0, 1], nonnegative flows vanishing outside each region's neighbours, balanced flows p_ij P_i =
p_ji P_j and proportional outflow ∑_j f_ij = ρ P_i. The efficiency law has values in [0, 1] almost
surely. The affine-objective and minimization clauses assume a valid compartment state, a
probability law of the efficiencies with integrable coordinates of means `θ`, and allocations `x`
and `y` feasible for the given caps and budget. The greedy-allocation, rolling-cap and
parameter-update clauses assume a valid history (nonnegative allocations, zero outside the
controlled regions, nonnegative rolling caps), a valid compartment state and a nonnegative budget.
The source's numerical study takes `q.cost = q.population`.
The zero-flow case needs a separate turnover convention. Compartment admissibility is an
explicit input condition, not a claim that arbitrary discrete rates preserve fractions.
Periods start at one. The displayed cap is interpreted after the period's action and used
for the next decision. Nonnegative loss items need not consume a budget constrained by `≤`.
For an efficiency law, coordinate integrability and means specify the expectation; independence
is needed only for the policy's conditional draws. State and budget dependence on history is
measurable. `sirdStep_eq_sirEuler` relates the step to the SIR system.

## Sources

- D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4, https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783, https://doi.org/10.1016/j.omega.2022.102783.
