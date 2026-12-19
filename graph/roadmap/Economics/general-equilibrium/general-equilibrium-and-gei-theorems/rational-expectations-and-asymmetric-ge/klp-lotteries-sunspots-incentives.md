# Kehoe-Levine-Prescott lotteries, sunspots and incentives

Two ways of convexifying incentive-constrained economies, trading lotteries and trading claims contingent on an extrinsic sunspot, give the same equilibrium allocations when incentive constraints are imposed ex ante, and both satisfy the welfare theorems.

**Setting.** Start from an incentive-constrained lottery economy with types $\theta\in\Theta$, finite outcome set $A\times Q\times C$ and consumption sets $X_\theta$. The sunspot economy adds a public extrinsic variable $\eta$, uniformly distributed on $[0,1]$ and independent of fundamentals, and complete markets in $\eta$-contingent deterministic contracts. A sunspot plan for type $\theta$ is a measurable map from $\eta$ to outcomes; it is admissible if the induced distribution over $A\times Q\times C$ lies in $X_\theta$, so incentive constraints are imposed ex ante, before $\eta$ is realized.

**Theorem (Kehoe, Levine and Prescott 2002).** In the source's equal-utility-by-type sunspot model, a sunspot equilibrium allocation and price function with transfers induce an equivalent lottery equilibrium allocation and price with the same transfers. Conversely a lottery equilibrium with transfers has an equivalent feasible sunspot implementation at constant sunspot prices and the same transfers. The first welfare theorem holds under the source's nonsatiation assumptions, and the sunspot second welfare theorem supports Pareto efficient equal-utility allocations with transfers.

## Expansion

- Since $\eta$ is atomless, every lottery over finitely many outcomes is the distribution of some measurable sunspot plan, and conversely.
- Show that sunspot prices integrate to linear lottery prices and that budget sets correspond under this map.
- Transfer equilibrium conditions both ways using linearity of expected utility and ex-ante incentive constraints.
- Deduce the welfare theorems in the sunspot economy from the lottery-economy welfare theorems.

## Depends on

- [Incentive-constrained lottery economy](incentive-constrained-lottery-economy.md)
- [Sunspot economy with extrinsic uncertainty](../incomplete-markets-and-sunspots/sunspot-economy-extrinsic-uncertainty.md)

## Proof depends on

- [Prescott-Townsend welfare theorems with private information](prescott-townsend-welfare-theorems.md)

## Sources

- Kehoe, T. J., Levine, D. K. and Prescott, E. C. (2002). [Lotteries, sunspots, and incentive constraints, *Journal of Economic Theory* 107, 39-69](https://doi.org/10.1006/jeth.2001.2792).
