# Weyl insulating tariffs

A multi-sided platform can make each side's participation independent of the others through insulating tariffs, removing coordination failures; the profit-maximizing allocation then departs from the optimum through classical market power and a Spence distortion that weights marginal rather than average users.

**Setting.** A monopoly platform serves sides $i=1,\dots,m$. Agents on side $i$ have heterogeneous interaction values for the participation $N_j$ of other sides, and participation on side $i$ falls in the side-$i$ price. Serving a side-$i$ agent costs $c_i$. An insulating tariff makes the price on side $i$ a function of the other sides' participation such that $N_i$ is the same whatever the other sides do.

**Theorem (Weyl 2010).** (a) Suppose that for each side, at every profile of other-side participation, demand is continuous and strictly decreasing in own price on a range attaining the target participation $N_i$. Then the corresponding inverse-demand tariffs implement the feasible target vector $N$ as the unique participation equilibrium.

(b) At a differentiable interior profit maximum,

$$
p_i=c_i+\mu_i-\sum_{j\ne i}\tilde b_{ij}N_j ,
$$

where $\mu_i$ is the classical market-power markup on side $i$ and $\tilde b_{ij}$ is the average interaction value that the marginal side-$j$ participants derive from side $i$; at a differentiable interior welfare optimum the market-power term $\mu_i$ is absent and $\tilde b_{ij}$ is replaced by $\bar b_{ij}$, the average over all side-$j$ participants.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write participation as a function of each side's net utility threshold; invert to obtain prices that hold the participating mass on every side fixed regardless of other sides, which is insulation.
- Choose participation directly: profit becomes a function of $N$ only, removing equilibrium selection.
- The first-order condition in $N_i$ gives cost, the market-power term, and the marginal-user interaction value extracted from other sides.
- The planner instead values interactions at average users, and the gap is the Spence distortion.

## Sources

- E. Glen Weyl, A price theory of multi-sided platforms, American Economic Review 100(4) (2010), 1642-1672: [doi:10.1257/aer.100.4.1642](https://doi.org/10.1257/aer.100.4.1642)
