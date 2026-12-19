# Three harvesting rates for a logistic equation with carrying capacity eight

Consider $x'=0.1x(8-x)-h$ starting at a positive state. Only positive population states and the stated positive equilibria are considered here.

- For $h=1$ the two equilibria are $B\approx1.55$ and $A\approx6.45$. A solution starting above $B$ tends to $A$; a solution starting at $B$ remains there. Below $B$ the population decreases while positive.
- For $h=1.6$ the only equilibrium is $4$. A solution starting above $4$ tends to $4$, one starting at $4$ stays there, and one starting below $4$ decreases while positive.
- For $h=2$ there is no equilibrium, and the population decreases toward zero from every positive initial state.

## Depends on

- [Logistic equation with a constant removal rate](constant-removal-equation.md): The removal rate is fixed independently of the population.

## Proof depends on

- [Monotone convergence from above](../../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/tendsto-of-forall-mem-ioc-neg.md)
- [Monotone convergence from below](../../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/tendsto-of-forall-mem-ico-pos.md)
- [Equilibrium threshold for constant logistic harvesting](equilibrium-threshold.md): the three rates have two, one and no equilibria respectively.
- [Mean value theorem for real functions](../../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the sign of the rate between equilibrium levels gives the direction of motion there.
- [Intermediate value theorem](../../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the continuous quadratic rate cannot change sign between consecutive equilibria without another zero.
- [Inward-pointing coordinate boxes are forward invariant](../maps-to-icc-of-inward.md): in one dimension the attracting cases are trapped between the starting state and the attracting equilibrium.
- [Forward solutions in an inward-pointing coordinate box](../exists-forward-solution-in-icc.md): forward solutions on the trapping intervals in the attracting cases.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §1.6, numerical example on pp. 53–54, Figures 1.13–1.15 and the footnote to Figure 1.14’s discussion: the three rates, equilibrium levels and qualitative motion. No first-hitting-time statement is attributed to these examples.
