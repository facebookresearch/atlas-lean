# Hulten's theorem

**Theorem.** In an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md), suppose equilibrium output $Y(A)$ is differentiable at $A$. Then, at $A$, for every producer $i$,

$$\frac{\partial \log Y}{\partial \log A_i} = \lambda_i,$$

the equilibrium sales share of producer $i$ in GDP.

The source derives this from the first welfare theorem: the equilibrium solves the planner's problem, prices are the multipliers on the resource constraints, and the envelope theorem gives the derivative.

## Depends on

- [Efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md)

## Proof depends on

None.

## Proof sketch

A proof must write out:

- the planner's problem: maximize $D(c)$ over feasible allocations given $A$, with $Y(A)$ its value, and the statement that competitive equilibria are planner optima, with the hypotheses this uses (constant returns, no distortions, local nonsatiation of $D$);
- the envelope step: the derivative of the planner's value in $A_i$ equals the multiplier on good $i$'s resource constraint times $F_i$ at the optimum. This needs differentiability and a constraint qualification, or a direct supporting-hyperplane argument at a differentiable point;
- the identification of the multipliers with equilibrium prices, normalized so that $\sum_j p_j c_j$ is the multiplier on income, which turns the derivative into $\lambda_i$.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 2, Theorem 1, after Hulten (1978). Locators are to NBER Working Paper 23145, revised September 2018, pp. 7–8.
