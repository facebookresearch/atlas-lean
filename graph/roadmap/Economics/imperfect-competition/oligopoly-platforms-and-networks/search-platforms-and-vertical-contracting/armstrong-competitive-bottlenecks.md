# Armstrong competitive bottlenecks

When one side of a two-sided market joins a single platform and the other side joins all platforms, platforms compete hard for the single-homing side but hold a monopoly over access to it, so multihoming agents are charged more than is efficient when their participation responds to the fee.

**Setting.** Two symmetric platforms with lump-sum fees and per-agent costs $f_1,f_2$. Side-1 agents have unit mass and single-home, choosing a platform by Hotelling preferences with transport parameter $t>0$, the platforms standing at the two ends of the line; each benefits $\alpha_1\ge 0$ per side-2 agent on its platform. Side-2 agents may join both platforms; each benefits $\alpha_2>0$ per side-1 agent reached and has a separate cost of joining each platform, and utility is quasilinear. So side-2 participation on each platform depends only on that platform's fee $p_2$ and its side-1 membership $N$; it is $H(\alpha_2N-p_2)$ for a nondecreasing function $H$. Attention is on symmetric equilibria with full side-1 coverage. For the choice of the side-2 fee assume that a platform keeps its share $\frac12$ of side 1 when it replaces its equilibrium side-2 fee by any other fee $q$ and changes its side-1 fee by as much as the benefit $\alpha_1H(\frac{\alpha_2}2-q)$ of its side-1 members changes. Side-1 agents then compare the platforms as before, so the old shares remain possible; they are the only possible ones, for instance, if all side-1 agents always join a platform and $t>\alpha_1\alpha_2H'$ everywhere. For the fee formula below let $H$ be differentiable, and let the participation on both sides be, near the equilibrium, a unique smooth function of all fees; this holds if $t>\alpha_1\alpha_2H'$ there. Uniqueness near the equilibrium does not give the first assumption, because after a large change of the fees another participation, with a smaller share, can be possible too.

**Theorem (Armstrong 2006).** In symmetric equilibrium:

- each platform chooses its side-2 fee to maximize the joint surplus of itself and its own side-1 members from side-2 participation, ignoring side-2 surplus;
- consequently, when side-2 participation is interior and strictly decreasing in the fee, the side-2 fee exceeds the level that maximizes total welfare, and side-2 participation is too low (if all side-2 agents join up to a common reservation price, the fee extracts their surplus without lowering participation);
- competition for side-1 agents passes to them, through low side-1 fees, what one more side-1 agent adds to revenue from side 2: at symmetric fees that form an interior optimum, and with $z=\frac{\alpha_2}2-p_2$, $p_1=f_1+t-\alpha_2H(z)-\frac{\alpha_1\alpha_2}2H'(z)$, which may be below cost. The last term is there because an agent who changes the platform also makes the rival less attractive to side 1, since the rival then loses side-2 agents.

## Depends on

- [Hotelling linear city model](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city model](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Expansion

- Because side-2 agents multihome, a platform is the only way to reach its side-1 members, so its side-2 fee faces no rival.
- Holding side-1 utility fixed, a platform chooses the side-2 fee to maximize profit plus side-1 members' interaction gains, since those gains can be recovered through side-1 fees. With the net side-1 fee $p_1-\alpha_1H$ held fixed, $N$ stays at $\frac12$ by the assumption in the setting, so the platform maximizes $(p_2-f_2+\alpha_1N)H(\alpha_2N-p_2)$ over all side-2 fees; at a smooth interior optimum with $H'>0$ this gives $p_2-f_2+\alpha_1N=H/H'>0$.
- The welfare optimum would also count side-2 surplus, which gives the lower fee $p_2=f_2-\alpha_1N$, so the equilibrium fee is too high when participation is interior. If all side-2 agents join up to a common reservation price, a higher fee up to that price only moves surplus.
- For the side-1 fee let $N$ be the share of platform $A$, and keep its side-2 threshold $z=\alpha_2N-p_2^A$ fixed. The fees of platform $B$ are fixed, but its side-2 participation $H_B=H(\alpha_2(1-N)-p_2^B)$ is not. The indifferent side-1 agent gives $p_1^A=p_1^B+t(1-2N)+\alpha_1(H(z)-H_B)$, so $dp_1^A/dN=-2t+\alpha_1\alpha_2H_B'$, and $dp_2^A/dN=\alpha_2$. The derivative of the profit $(p_1^A-f_1)N+(p_2^A-f_2)H(z)$ vanishes at $N=\frac12$, which gives the formula for $p_1$. The benefit $\alpha_1H$ that side-1 agents get is already part of the fee $p_1$.
- The average side-2 profit per side-1 agent is a different number from the reduction of $p_1$: for $\alpha_1=f_1=f_2=0$, $\alpha_2=t=1$ and $H(z)=z$ on $[0,1]$ one gets $p_2=\frac14$ and $p_1=1-\frac14=\frac34$, while that average is $\frac18$.
- For an example with $\alpha_1>0$ take $\alpha_1=\alpha_2=1$, $f_1=0$, $f_2=\frac12$, $t=2$ and $H(z)=\min(\max(z,0),1)$. Then $p_1=\frac54$ and $p_2=\frac14$ at both platforms form an equilibrium, with $H=\frac14$ and profit $\frac9{16}$ each. A platform that deviates and gets the share $N$ and the side-2 participation $h$ earns at most $\frac52N-3N^2+(2N-\frac12)h-h^2\le2N-2N^2+\frac1{16}\le\frac9{16}$.

## Sources

- Mark Armstrong, Competition in two-sided markets, RAND Journal of Economics 37(3) (2006), 668-691: [doi:10.1111/j.1756-2171.2006.tb00037.x](https://doi.org/10.1111/j.1756-2171.2006.tb00037.x)
