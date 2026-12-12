# Lucas-Stokey time consistency via debt structure

In a real economy without capital, the Ramsey tax plan can be made time consistent by having each government bequeath to its successor a suitably chosen structure of state-contingent real debt, whereas in a monetary economy nominal liabilities generally leave an incentive to deviate.

**Setting.** Exogenous Markov government spending $g_t$ on a finite state space; a representative household with utility $\mathbb{E}_0\sum_t\beta^tu(c_t,\ell_t)$, $\beta\in(0,1)$, $u$ strictly increasing, strictly concave, $C^2$; technology $c_t+g_t=1-\ell_t$; proportional labor taxes and complete markets in state-contingent real debt of all maturities. Let $b_{t,j}$ be the inherited real payment at horizon $j$ contingent on its history. The date-$t$ government must satisfy feasibility and the implementability constraint

$$
\mathbb{E}_t\sum_{j\ge0}\beta^j\left(u_c c_{t+j}-u_\ell(1-\ell_{t+j})\right)=\mathbb{E}_t\sum_{j\ge0}\beta^j u_c(c_{t+j},\ell_{t+j})b_{t,j},
$$

with convergent sums. Require a sufficient optimality criterion for the continuation Ramsey problems, not merely uniqueness of their interior optima.

**Theorem (Lucas and Stokey 1983).** Assume each continuation Ramsey problem has a unique interior solution. Then for the date-0 Ramsey allocation there exist state-contingent debt obligations $\{b_t\}$ of all maturities such that, for every $t$, the continuation of the date-0 allocation solves the date-$t$ Ramsey problem given the inherited obligations; the Ramsey plan is time consistent. In the corresponding cash-in-advance monetary economy with initial nominal liabilities, the date-$t$ planner can gain by changing the price level, and the date-0 plan is not time consistent except in special cases.

## Expansion

- Write Ramsey first-order conditions with multiplier on implementability; the date-0 solution makes allocations depend only on the current state and a constant multiplier.
- Choose the inherited maturity structure so that the date-$t$ implementability constraint holds at the date-0 continuation and its multiplier equals the date-0 multiplier.
- With a unique interior solution, the matching first-order conditions imply the continuation is the date-$t$ optimum; nominal debt adds a price-level instrument that breaks this matching.

## Depends on

- [Kydland-Prescott time inconsistency of optimal plans](kydland-prescott-time-inconsistency.md)

## Proof depends on

None.

## Sources

- Robert E. Lucas Jr. and Nancy L. Stokey, Optimal fiscal and monetary policy in an economy without capital, Journal of Monetary Economics 12(1), 55-93, 1983: [doi:10.1016/0304-3932(83)90049-1](https://doi.org/10.1016/0304-3932(83)90049-1)
