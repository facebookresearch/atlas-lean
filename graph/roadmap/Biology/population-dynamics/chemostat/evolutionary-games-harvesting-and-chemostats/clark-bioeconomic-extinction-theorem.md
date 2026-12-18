# Clark's fundamental equation of renewable resources and bioeconomic extinction

This node covers C. W. Clark's optimal-harvesting and bioeconomic-extinction theorem (1973, 1976) for a renewable biological population $x(t) \ge 0$ with concave net growth $F(x)$ ($F(0) = F(K) = 0$, $F'(0) = r > 0$) harvested at rate $h(t) \in [0, h_{\max}]$ to maximize discounted net revenue $\int_0^\infty e^{-\delta t}\,(p - c(x(t)))\,h(t)\,dt$ (price $p > 0$, unit harvest cost $c(x)$ decreasing in stock $x$, discount rate $\delta > 0$). By Pontryagin's maximum principle:

1. *Fundamental Equation of Renewable Resource Economics*: Any singular interior optimal equilibrium stock $x^* \in (0, K)$ satisfies the modified golden rule

    $$
    F'(x^*) - \frac{c'(x^*)\, F(x^*)}{p - c(x^*)} = \delta.
    $$

2. *Bioeconomic extinction theorem*: Clark's condition for extinction to be optimal is $p > c(0)$ (harvesting remains profitable down to zero stock) and $\delta > F'(0) = r$ (the discount rate exceeds the species' maximum biotic potential). At $x = 0$ the left side of the fundamental equation reduces to $F'(0) = r$: the stock-effect term $c'(x)F(x)/(p - c(x))$ vanishes there because $F(0) = 0$ (with $c$ differentiable at $0$ and $p > c(0)$). For constant unit cost $c(x) \equiv c < p$, concavity gives $F'(x) \le r < \delta$ on $(0, K)$, the fundamental equation has no root, and every optimal policy drives the biological population to extinction, in finite time when $h_{\max} > F$ on $[0, K]$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Optimal-control formulation of discounted renewable-resource harvesting $\dot{x} = F(x) - h$ with $0 \le h \le h_{\max}$ and Pontryagin Hamiltonian $H$.
2. Derivation of the singular control arc and Clark's fundamental equation $F'(x^*) - c'(x^*)F(x^*)/(p - c(x^*)) = \delta$, plus bang–bang approach optimality.
3. Proof of Clark's bioeconomic extinction theorem under $p > c(0)$ and $\delta > r$: for constant unit cost $c < p$, every optimal policy drives the stock extinct (in finite time when $h_{\max} > F$ on $[0, K]$); comparison with maximum sustainable yield $F'(x_{\mathrm{MSY}}) = 0$.

## Sources

- C. W. Clark, "Profit maximization and the extinction of animal species", *Journal of Political Economy* 81 (1973), 950–961.
- C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*, 2nd ed., Wiley, New York, 1990.
