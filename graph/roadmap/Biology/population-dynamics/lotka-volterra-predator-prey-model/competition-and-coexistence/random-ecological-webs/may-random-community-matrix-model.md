# May's random ecological community matrix ensemble

May's random ecological web models the Jacobian (community matrix) at a feasible $S$-species equilibrium as $M = -d I_S + A$, combining uniform self-regulation $-d < 0$ with a sparse random interaction matrix $A$ of connectance $C \in (0, 1]$ and off-diagonal interaction variance $\sigma^2 > 0$.

**Definition.** Fix species richness $S \ge 2$, uniform intraspecific self-regulation rate $d > 0$, connectance $C \in (0, 1]$, interaction strength scale $\sigma > 0$, and a zero-mean real probability distribution $\nu$ with variance $\sigma^2$ and finite fourth moment ($\int u^4\, d\nu(u) < \infty$).

1. **Unstructured May community matrix:** Let $M_S = -d I_S + A_S \in \mathbb{R}^{S \times S}$, where $A_{ii} = 0$ and the off-diagonal entries $\{A_{ij} : i \ne j\}$ are independent and identically distributed: with probability $1 - C$, $A_{ij} = 0$, and with probability $C$, $A_{ij} \sim \nu$. Thus $\mathbb{E}[A_{ij}] = 0$ and $\operatorname{Var}(A_{ij}) = C \sigma^2$ for all $i \ne j$.
2. **Pairwise-correlated (structured) ensemble:** More generally, the unordered off-diagonal pairs $\{(A_{ij}, A_{ji}) : 1 \le i < j \le S\}$ are independent identically distributed random pairs with marginal mean $0$, marginal variance $C\sigma^2$, finite fourth moment, and pairwise correlation

$$\rho = \frac{\mathbb{E}[A_{ij} A_{ji}]}{C \sigma^2} \in [-1, 1],$$

capturing unstructured webs ($\rho = 0$), predator–prey antisymmetry ($\rho < 0$), and mutualistic or competitive symmetry ($\rho > 0$). The community equilibrium is **locally asymptotically stable** when $M_S$ is Hurwitz: $\max_{1 \le k \le S} \operatorname{Re}(\lambda_k(M_S)) < 0$.

## Depends on

- [Generalized n-species Lotka–Volterra system and permanence](../permanence-and-coexistence/generalized-n-species-lotka-volterra-system.md)

## Proof depends on

None.

## Sources

- R. M. May, "Will a Large Complex System be Stable?", *Nature* 238 (1972), 413–414. <https://doi.org/10.1038/238413a0>
- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208, Sec. "Random". <https://doi.org/10.1038/nature10832>
