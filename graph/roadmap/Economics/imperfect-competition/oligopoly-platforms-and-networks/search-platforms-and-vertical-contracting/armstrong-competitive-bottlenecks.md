# Armstrong competitive bottlenecks

When one side of a two-sided market joins a single platform and the other side joins all platforms, platforms compete hard for the single-homing side but hold a monopoly over access to it, so multihoming agents are charged more than is efficient.

**Setting.** Two symmetric platforms with lump-sum fees and per-agent costs $f_1,f_2$. Side-1 agents single-home, choosing a platform by Hotelling preferences with transport parameter $t>0$; each benefits $\alpha_1\ge 0$ per side-2 agent on its platform. Side-2 agents may join both platforms; each benefits $\alpha_2>0$ per side-1 agent reached, and side-2 participation on each platform depends only on that platform's fee and its side-1 membership. Attention is on symmetric equilibria with full side-1 coverage.

**Theorem (Armstrong 2006).** In symmetric equilibrium:

- each platform chooses its side-2 fee to maximize the joint surplus of itself and its own side-1 members from side-2 participation, ignoring side-2 surplus;
- consequently the side-2 fee exceeds the level that maximizes total welfare, and side-2 participation is too low;
- competition for side-1 agents passes the rents earned on side 2 to side 1 through low side-1 fees, which may be below cost.

## Depends on

- [Hotelling linear city model](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city model](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Expansion

- Because side-2 agents multihome, a platform is the only way to reach its side-1 members, so its side-2 fee faces no rival.
- Holding side-1 utility fixed, a platform chooses the side-2 fee to maximize profit plus side-1 members' interaction gains, since those gains can be recovered through side-1 fees.
- The welfare optimum would also count side-2 surplus, so the equilibrium fee is too high.
- Hotelling competition for side 1 then gives side-1 fees equal to cost plus $t$ minus the per-agent side-2 rents.

## Sources

- Mark Armstrong, Competition in two-sided markets, RAND Journal of Economics 37(3) (2006), 668-691: [doi:10.1111/j.1756-2171.2006.tb00037.x](https://doi.org/10.1111/j.1756-2171.2006.tb00037.x)
