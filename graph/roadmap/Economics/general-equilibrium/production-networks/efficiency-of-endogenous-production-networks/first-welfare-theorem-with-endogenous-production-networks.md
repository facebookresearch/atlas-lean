# First welfare theorem with endogenous production networks

Consider an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) satisfying Assumptions 1 and 2, in which every $F_i$ is differentiable with no distortions, $\mu_i = 0$ for every $i$. Let $(P^*, S^*, C^*, L^*, X^*, Y^*)$ be an equilibrium.

**Theorem.** The equilibrium allocation $(S^*, L^*, X^*, C^*)$ is an [efficient allocation](efficient-allocation-with-endogenous-production-networks.md), and $S^*$ is an efficient production network.

**Proof.** The equilibrium allocation is feasible:

- labor clears, $\sum_j L^*_j = 1$;
- with $\mu = 0$, the goods market clears,

    $$C^*_j + \sum_i X^*_{ij} = Y^*_j = F_j(S^*_j, A_j(S^*_j), L^*_j, X^*_j).$$

With $\mu = 0$ there are no rebates, so the household's budget is $\sum_j P^*_j C_j \le 1$, and $C^*$ maximizes $u$ on it.

*Unit costs bound the value of output.* Fix $j$, a supplier set $S_j$ and a plan $(L_j, X_j) \ge 0$ with output $y = F_j(S_j, A_j(S_j), L_j, X_j)$. We claim

$$P^*_j\, y \le L_j + \sum_{k \in S_j} P^*_k X_{jk}.$$

- If $y = 0$, this holds because prices are positive and inputs nonnegative.
- If $y > 0$, constant returns to scale make $(L_j, X_j)/y$ a plan with output $1$. So $L_j + \sum_k P^*_k X_{jk} \ge y\, K_j(S_j, A_j(S_j), P^*)$. By contestability and cost minimization in the equilibrium,

    $$P^*_j = K_j(S^*_j, A_j(S^*_j), P^*) = \min_{T_j} K_j(T_j, A_j(T_j), P^*) \le K_j(S_j, A_j(S_j), P^*).$$

*Every feasible consumption is affordable.* Let $(S, L, X, C)$ be any feasible allocation. Multiplying the goods constraint by $P^*_j > 0$ and applying the bound,

$$P^*_j C_j + \sum_i P^*_j X_{ij} \le P^*_j F_j\bigl(S_j, A_j(S_j), L_j, X_j\bigr) \le L_j + \sum_k P^*_k X_{jk}.$$

Summing over $j$, the double sums $\sum_j \sum_i P^*_j X_{ij}$ and $\sum_j \sum_k P^*_k X_{jk}$ are equal. Hence $\sum_j P^*_j C_j \le \sum_j L_j \le 1$.

So $C$ lies in the household's budget set at prices $P^*$, and $u(C) \le u(C^*)$. The equilibrium allocation is therefore efficient. Every network $S$ has $U(S) \le u(C^*) \le U(S^*)$, so $S^*$ attains $\max_S U(S)$. ∎

The source proves this part of its efficiency theorem with first-order conditions and differentiable production functions. The argument here uses only contestability, cost minimization, constant returns to scale and the household's optimization.

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Efficient allocation with endogenous production networks](efficient-allocation-with-endogenous-production-networks.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.3, Theorem 3, part 1, pp. 43–44, and its proof in Appendix A, p. 71.
