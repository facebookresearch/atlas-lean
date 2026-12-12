# Chamley–Judd Zero Long-Run Capital Income Tax Theorem

Judd (1985) and Chamley (1986) studied how a government that commits to a tax path should split the burden between capital income and labor income in an economy where capital is accumulated by forward-looking savers. Both found that, if the optimal plan settles down to a steady state, the tax rate on capital income tends to zero: a permanent capital income tax compounds into an ever larger distortion of the intertemporal choice, so in the long run revenue should come from other sources. Judd showed that this conclusion survives even when the government cares only about workers who own no capital.

## Statement

Work in the growth economy with capital of [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md), with $U$ and $F$ satisfying the smoothness and concavity conditions stated there, capital income tax rates bounded above by the finite constant $\bar\tau$ of that page, and government spending $g(s)$ converging to a constant.

1. **Representative household (Chamley).** Let a Ramsey plan with capital income tax path $\tau_k(s) \le \bar\tau$ be given, and suppose that both the plan's allocation $(c(s), l(s), k(s))$ and its multipliers, the costate of capital and the multiplier on the household's implementability constraint, converge to finite limits with vanishing allocation time derivatives, nonzero limiting capital costate, and an interior limiting allocation. Then

    $$
    \lim_{s \to \infty} \tau_k(s) = 0.
    $$

2. **Capitalists and workers (Judd).** In Judd's variant, let the government maximize any weighted sum of the two classes' utilities, including the case in which only workers' utility carries weight. If both the Ramsey plan's allocation and its multipliers converge to finite limits with vanishing allocation time derivatives, nonzero limiting capital costate, and an interior limiting allocation, then the limiting tax rate on capital income is again zero.

The convergence hypotheses on the multipliers are part of the theorem: Straub and Werning (2020) show that optimal plans need not satisfy them, and that the limiting capital income tax can then remain positive.

## Depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)
- [Ramsey–Cass–Koopmans Economy](../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md)

## Proof depends on

- [Euler Equation and Transversality](../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/recursive-dynamic-programming/euler-equation-and-transversality.md)
- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

1. **Primal formulation.** Use the household's Euler equation, budget constraint and transversality condition to eliminate prices and taxes, so that a competitive equilibrium is described by the resource constraint together with a single implementability constraint on the allocation.
2. **Planner's necessary conditions.** Write the current-value Hamiltonian of the government's problem with costates for capital and for the implementability constraint, and derive the costate equation for capital, which states that the shadow return to capital equals the discount rate plus the marginal product of capital.
3. **Steady-state comparison.** At the assumed limit, the planner's costate equation gives $F_k = \rho$, while the household's Euler equation in a steady state gives $(1 - \tau_k) F_k = \rho$; comparing the two forces $\tau_k = 0$. For Judd's variant, carry out the same comparison with the capitalists' Euler equation, whose steady state also pins the after-tax return to $\rho$.

The expansion needs a page on Pontryagin's maximum principle for infinite-horizon problems with an integral constraint, which steps 2 and 3 use.

## Sources

- Kenneth L. Judd, "Redistributive taxation in a simple perfect foresight model", *Journal of Public Economics* 28(1):59–83, 1985, [doi:10.1016/0047-2727(85)90020-9](https://doi.org/10.1016/0047-2727(85)90020-9).
- Christophe Chamley, "Optimal Taxation of Capital Income in General Equilibrium with Infinite Lives", *Econometrica* 54(3):607–622, 1986, [doi:10.2307/1911310](https://doi.org/10.2307/1911310).
- Ludwig Straub and Iván Werning, "Positive Long-Run Capital Taxation: Chamley–Judd Revisited", *The American Economic Review* 110(1):86–119, 2020, [doi:10.1257/aer.20150210](https://doi.org/10.1257/aer.20150210).
