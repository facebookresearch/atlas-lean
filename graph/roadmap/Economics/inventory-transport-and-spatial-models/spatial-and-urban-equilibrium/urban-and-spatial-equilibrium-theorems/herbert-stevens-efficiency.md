# Herbert–Stevens equivalence of equilibrium and efficiency

In the monocentric city without externalities, every competitive land-market equilibrium solves the Herbert–Stevens surplus-maximisation problem at its own utility levels, so equilibrium land use is efficient. Conversely, a solution supported by multipliers for land and population is an equilibrium after compensating income transfers.

**Setting.** Take the monocentric city model with household types $k=1,\dots,m$, populations $N_k>0$, incomes $Y_k$, commuting costs $T_k$ and utility functions $U_k$, with $Z_k(s,u)$ the composite-good requirement. For target utilities $u=(u_1,\dots,u_m)$, the Herbert–Stevens problem $\mathrm{HS}(u)$ chooses household densities $n_k(x)\ge 0$ and lot sizes $s_k(x)>0$ to maximise

$$
S=\int_0^{\infty}\sum_{k=1}^{m}n_k(x)\big(Y_k-T_k(x)-Z_k(s_k(x),u_k)-R_As_k(x)\big)\,dx
$$

subject to $\sum_k n_k(x)s_k(x)\le L(x)$ for all $x$ and $\int_0^\infty n_k(x)\,dx=N_k$ for all $k$.

**Theorem (Herbert and Stevens 1960; Fujita 1989).**

1. If $(u^*,R,n,s)$ is a closed-city equilibrium under absentee landownership, then $(n,s)$ solves $\mathrm{HS}(u^*)$, and the maximal surplus equals the total differential rent $\int_0^\infty(R(x)-R_A)L(x)\,dx$.
2. Conversely, suppose an optimal solution of $\mathrm{HS}(u)$ admits an attained supporting dual with an integrable land-price multiplier and population multipliers for all types, with equality of the primal and dual values. The solution and those multipliers yield a compensated equilibrium: the adjusted land rent is agricultural rent plus the land multiplier, and the population multipliers determine the type-specific income adjustments. Specify ownership and the transfer budget separately.
3. Equilibrium allocations are efficient: no feasible allocation gives every household at least its equilibrium utility, and a set of households of positive measure strictly more, without lowering the total differential rent. Allocations that agree almost everywhere are identified.

## Expansion

- Note that the integrand of $S$ per household is at most $s_k(x)(\psi_k(x,u_k)-R_A)$, with equality at the bid-max lot size.
- Use the land constraint to bound $S$ by $\int(\max_k\psi_k(x,u_k)-R_A)^+L(x)\,dx$, which the equilibrium attains because land goes to the highest bidder.
- For the converse, take the Lagrangian of $\mathrm{HS}(u)$; the multiplier on land is a rent schedule, and the population multipliers define the transfers.

## Depends on

- [Monocentric city model](monocentric-city-model.md)

## Proof depends on

- [Monocentric city model](monocentric-city-model.md)

## Sources

- Fujita, M. (1989). Urban Economic Theory: Land Use and City Size. Cambridge University Press. [doi:10.1017/cbo9780511625862](https://doi.org/10.1017/cbo9780511625862) (Herbert–Stevens model and equivalence theorems)
