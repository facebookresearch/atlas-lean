# Efficiency with distortions

Consider an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) satisfying Assumptions 1 and 2, in which every $F_i$ is differentiable. Let $(P^*, S^*, C^*, L^*, X^*, Y^*)$ be an equilibrium. Efficiency refers to [efficient allocations and efficient production networks](efficient-allocation-with-endogenous-production-networks.md).

**Theorem.**

1. If $\mu_i = \mu_0 > 0$ and $\lambda_i = 1$ for every $i$, and $(\emptyset, \dots, \emptyset)$ is the unique efficient production network, then the equilibrium allocation is efficient.
2. If $\mu_i = \mu_0 > 0$ and $\lambda_i = 1$ for every $i$, and $(\emptyset, \dots, \emptyset)$ is not an efficient production network, then the equilibrium allocation is not efficient.
3. If $\mu_i > 0$ and $\mu_i \ne \mu_{i'}$ for some industries $i, i'$, then the equilibrium allocation is not efficient.

The case of no distortions is the [first welfare theorem with endogenous production networks](first-welfare-theorem-with-endogenous-production-networks.md). The case of wasted output, $(1 - \lambda_i)\mu_i > 0$, is [wasted output makes the equilibrium inefficient](wasted-output-makes-the-equilibrium-inefficient.md).

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Efficient allocation with endogenous production networks](efficient-allocation-with-endogenous-production-networks.md)

## Proof depends on

None.

## Proof sketch

The source proves these parts by comparing the first-order conditions of the planner's problem, for a fixed network, with the equilibrium conditions. A proof must write out:

- that the planner's problem (A5) for a fixed network is a concave program: concavity of each $F_j$ in $(L_j, X_j)$, which follows from constant returns to scale and quasi-concavity for nonnegative functions; a constraint qualification; and the existence of a maximizer;
- the Karush–Kuhn–Tucker conditions with multipliers $(\chi_0, \chi)$, including the case of inputs at zero, where first-order conditions hold as inequalities, and the case of a household optimum at the boundary;
- the identification $\chi_j = K_j(S_j, A_j(S_j), \chi)$ from cost minimization at multiplier prices;
- in part 1, why the network $(\emptyset, \dots, \emptyset)$ is the equilibrium network, and the verification with $\chi_0 = 1 + \mu_0$ and $\chi = P^*$;
- in part 2, both the case $S^* = (\emptyset, \dots, \emptyset)$ and the case $S^* \ne (\emptyset, \dots, \emptyset)$, with the strict monotonicity of the unit cost in the price of a used input that the contradiction needs;
- in part 3, the computation that shows no multipliers can satisfy both the planner's and the equilibrium conditions when distortions differ.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.3, Theorem 3, parts 2–4, pp. 43–44, and its proof in Appendix A, equations (A5)–(A12), pp. 70–72.
