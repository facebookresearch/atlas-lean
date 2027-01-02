# Jones-Manuelli convex endogenous growth

Growth can be perpetual in a fully convex competitive economy without externalities: if the marginal product of capital stays above the effective discount rate as capital grows, competitive equilibria are optimal and consumption grows without bound at an asymptotically positive rate.

**Setting.** Time is continuous and labor is fixed at $L=1$. Output is $F(K)$ with $F:\mathbb{R}_+\to\mathbb{R}_+$ strictly increasing, concave, of class $C^1$ on $(0,\infty)$, and asymptotically AK:

$$
\lim_{K\to\infty}F'(K)=b,\qquad b-\delta_k>\rho,
$$

where $\delta_k\ge0$ is depreciation and $\rho>0$ the discount rate. Capital accumulates as $\dot K=F(K)-\delta_kK-C$, $K(0)=K_0>0$, and preferences are $\int_0^\infty e^{-\rho t}\frac{C^{1-\sigma}-1}{1-\sigma}\,dt$ with $\sigma>0$ (read as $\log C$ at $\sigma=1$) and $\rho>(1-\sigma)(b-\delta_k-\rho)/\sigma$, so optimal utility is finite. Markets are competitive with factor payments equal to marginal products, enforceable intertemporal budgets and the transversality condition.

**Theorem (Jones and Manuelli 1990).** Every competitive equilibrium allocation is Pareto optimal and conversely; the optimum is unique, $K(t)\to\infty$ and $C(t)\to\infty$, and

$$
\lim_{t\to\infty}\frac{\dot C(t)}{C(t)}=\frac{b-\delta_k-\rho}{\sigma}>0.
$$

## Depends on

- [AK endogenous growth technology](ak-endogenous-growth-technology.md)

## Proof depends on

- [Competitive decentralization of Ramsey-Cass-Koopmans optimal growth](../../ramsey-cass-koopmans-growth/ramsey-decentralization-welfare-equivalence.md)

## Expansion

- Convexity and the absence of externalities give both welfare theorems for this one-sector economy, so it suffices to study the planner's problem.
- The Euler equation $\dot C/C=(F'(K)-\delta_k-\rho)/\sigma$ has $F'(K)\ge b>\delta_k+\rho$ everywhere by concavity, so there is no steady state and consumption grows at a rate bounded below by a positive constant.
- Show $K\to\infty$ along the optimum using the transversality condition, so $F'(K(t))\to b$ and the growth rate converges to the stated limit.

## Sources

- [Jones and Manuelli, A convex model of equilibrium growth: theory and policy implications (1990)](https://doi.org/10.3386/w3241)
