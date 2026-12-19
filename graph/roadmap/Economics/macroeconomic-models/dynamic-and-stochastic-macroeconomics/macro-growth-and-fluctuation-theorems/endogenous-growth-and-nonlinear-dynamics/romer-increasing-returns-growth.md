# Romer competitive equilibrium with knowledge externalities

When each firm has a concave private technology but aggregate knowledge spills over to all firms, a competitive equilibrium with unbounded growth exists despite social increasing returns, and it grows more slowly than the social optimum because spillovers are not priced.

**Setting.** A unit mass of identical agents each holds knowledge $k$ and produces $F(k,K)$, where $K$ is aggregate knowledge, taken as given. Assume $F(k,K)=k^{\nu}K^{\gamma}$ with $0<\nu<1$, $\gamma>0$ and $\eta=\nu+\gamma>1$, so the private technology is concave while the social technology $F(k,k)=k^{\eta}$ has increasing returns. Knowledge accumulates as $\dot k=k\,g(I/k)$ with investment $I=F(k,K)-c\ge0$, where $g$ is concave, increasing, $g(0)=0$, and bounded: $g(z)<\bar\alpha$ for all $z\ge0$. Preferences are $\int_0^\infty e^{-\rho t}U(c)\,dt$ with $U$ strictly increasing and strictly concave, and $\rho>\eta\bar\alpha$ when $U$ is unbounded above, so utility is finite on feasible paths. A competitive equilibrium is a path $K(t)$ such that the solution $k(t)$ of the agent's problem, taking $K(\cdot)$ as given, satisfies $k(t)=K(t)$ for all $t\ge0$.

**Theorem (Romer 1986).** (i) A competitive equilibrium exists for every $k(0)=K(0)>0$. (ii) If $k(0)$ is large enough that investment is positive, then along the equilibrium $k(t)\to\infty$ and $c(t)\to\infty$, and the growth rate of $k$ does not converge to zero. (iii) The equilibrium is not Pareto optimal: the planner, who values knowledge at the social marginal product $F_k+F_K$, chooses strictly more investment at each state and faster growth.

## Depends on

None.

## Proof depends on

None.

## Expansion

- For a fixed aggregate path $K(\cdot)$ in a suitable class, the agent's concave problem has a unique solution; define the map from $K(\cdot)$ to the induced $k(\cdot)$.
- Bound paths in a weighted space using $g<\bar\alpha$ and show the map is continuous and maps a convex compact set into itself; a fixed point is an equilibrium.
- Along the equilibrium, the private return $F_k(k,k)=\nu k^{\eta-1}$ rises with $k$ because $\eta>1$, which sustains growth.
- Compare the planner's Euler equation, which uses $\eta k^{\eta-1}$, with the private one, which uses $\nu k^{\eta-1}$.

## Sources

- [Romer, Increasing returns and long-run growth, Journal of Political Economy 94 (1986)](https://doi.org/10.1086/261420)
