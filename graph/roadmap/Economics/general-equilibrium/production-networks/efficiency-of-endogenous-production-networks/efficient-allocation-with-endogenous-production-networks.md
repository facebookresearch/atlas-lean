# Efficient allocation with endogenous production networks

In an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md), a *feasible allocation* consists of:

- a network $S = (S_1, \dots, S_n)$;
- labor $L \in \mathbb{R}^n_{\ge 0}$;
- intermediate inputs $X_{ij} \ge 0$, with $X_{ij} = 0$ for $j \notin S_i$;
- consumption $C \in \mathbb{R}^n_{\ge 0}$;

such that

$$\sum_{i \in N} L_i \le 1, \qquad C_j + \sum_{i \in N} X_{ij} \le F_j\bigl(S_j, A_j(S_j), L_j, X_j\bigr) \quad (j \in N).$$

For a network $S$, let $U(S)$ be the supremum of $u(C)$ over the feasible allocations with network $S$. A feasible allocation is *efficient* if it maximizes $u(C)$ over all feasible allocations, with every network allowed. A network $S^E$ is an *efficient production network* if $S^E \in \arg\max_S U(S)$, with the maximum attained.

The economy has a representative household, so Pareto efficiency of an allocation is the same as maximizing the household's utility over feasible allocations. The network $(\emptyset, \dots, \emptyset)$ is *the unique efficient production network* if it is the only element of $\arg\max_S U(S)$.

Distortions do not enter feasibility: they are wedges in prices, and the output they waste appears only in equilibrium market clearing.

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.3, the efficiency of production networks and its footnote 16, p. 43, and Appendix A, the planner's problem (A5) in the proof of Theorem 3, p. 70.
