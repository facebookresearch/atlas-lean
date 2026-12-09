# Wasted output makes the equilibrium inefficient

Consider an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) satisfying Assumptions 1 and 2, in which every $F_i$ is differentiable and an equilibrium $(P^*, S^*, C^*, L^*, X^*, Y^*)$. Suppose some industry $i$ satisfies:

- $(1 - \lambda_i)\mu_i > 0$, so part of its distortion revenue is not rebated;
- $Y^*_i > 0$;
- the household's utility $u$ is strictly increasing in its consumption $C_i$ of good $i$.

**Theorem.** The equilibrium allocation $(S^*, L^*, X^*, C^*)$ is not an [efficient allocation](efficient-allocation-with-endogenous-production-networks.md).

**Proof.** Market clearing in the equilibrium gives

$$C^*_i + \sum_j X^*_{ji} = \Bigl(1 - (1 - \lambda_i)\frac{\mu_i}{1 + \mu_i}\Bigr) Y^*_i < Y^*_i = F_i\bigl(S^*_i, A_i(S^*_i), L^*_i, X^*_i\bigr),$$

where the inequality uses $(1 - \lambda_i)\mu_i > 0$ and $Y^*_i > 0$.

Let $C'$ equal $C^*$ except $C'_i = Y^*_i - \sum_j X^*_{ji} > C^*_i$. Then $(S^*, L^*, X^*, C')$ is feasible:

- labor is unchanged;
- good $i$ satisfies $C'_i + \sum_j X^*_{ji} = Y^*_i$;
- every other good satisfies its equilibrium market clearing, which is at most its output.

Since $u$ is strictly increasing in $C_i$, $u(C') > u(C^*)$. So the equilibrium allocation does not maximize utility over feasible allocations. ∎

The source argues by comparing an efficient allocation with the equilibrium's market clearing. This page states the two conditions that comparison uses, $Y^*_i > 0$ and strict monotonicity of $u$ in good $i$.

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Efficient allocation with endogenous production networks](efficient-allocation-with-endogenous-production-networks.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.3, Theorem 3, part 4, wasted output, p. 44, and its proof in Appendix A, p. 72.
