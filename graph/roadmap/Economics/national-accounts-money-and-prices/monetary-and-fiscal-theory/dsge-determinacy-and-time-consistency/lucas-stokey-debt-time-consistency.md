# Lucas-Stokey time consistency via debt structure

In a real economy without capital, the Ramsey tax plan can be made time consistent by having each government bequeath to its successor a suitably chosen structure of state-contingent real debt. Nominal liabilities, in contrast, leave an incentive to deviate by raising the price level if this lowers a harmful real burden without other costs.

**Setting.** Exogenous government spending $g_t$ is a Markov chain on a finite state space; a representative household has utility $\mathbb{E}_0\sum_t\beta^tu(c_t,\ell_t)$, $\beta\in(0,1)$, with $u$ strictly increasing, strictly concave and $C^2$; the technology is $c_t+g_t=1-\ell_t$; there are proportional labor taxes and complete markets in state-contingent real debt of all maturities. Let $b_{t,j}$ be the inherited real payment at horizon $j$ contingent on its history. The date-$t$ government maximizes the household's continuation utility subject to feasibility and the implementability constraint

$$
\mathbb{E}_t\sum_{j\ge0}\beta^j\bigl(u_c\,(c_{t+j}-b_{t,j})-u_\ell\,(1-\ell_{t+j})\bigr)=0,
$$

with convergent sums, where $u_c$, $u_\ell$ and the second derivatives below are taken at $(c_{t+j},\ell_{t+j})$. With a multiplier $\lambda_t$ on this constraint, an interior solution satisfies

$$
(1+\lambda_t)(u_c-u_\ell)+\lambda_t\bigl[(c-b_t)(u_{cc}-u_{c\ell})+(1-\ell)(u_{\ell\ell}-u_{c\ell})\bigr]=0
$$

at every horizon and at every history of positive probability.

**Theorem (after Lucas and Stokey 1983).** Let the date-$0$ Ramsey allocation for the inherited debt $b_0$ be interior with multiplier $\lambda_0\ne0$. Suppose that along it $u_{cc}\ne u_{c\ell}$ and that, for every $t$ and every history of positive probability,

$$
S_t=\mathbb{E}_t\sum_{j\ge0}\beta^j\,\frac{u_c\,(u_c-u_\ell)}{u_{cc}-u_{c\ell}}\ne0
$$

converges. Put

$$
b_{t,j}=b_{0,t+j}+\mu_t\,\frac{u_c-u_\ell}{u_{cc}-u_{c\ell}},
$$

where $\mu_t$ is the left side of the date-$t$ implementability constraint at the continuation of the date-$0$ allocation, computed with $b_{0,t+j}$ in place of $b_{t,j}$, divided by $S_t$. Then the continuation satisfies this constraint for $b_t$. Let also $1/\lambda_0+\mu_t\ne0$. Then the continuation satisfies the first-order conditions of the date-$t$ problem for the debt $b_t$, with the multiplier $\lambda_t$ given by $1/\lambda_t=1/\lambda_0+\mu_t$. If the first-order conditions and the constraints are sufficient for an optimum of the date-$t$ problems, for example because their Lagrangians are concave, the Ramsey plan is time consistent under this debt structure.

**Remark.** It is not enough that each date-$t$ problem has a unique interior solution: a function can have a unique interior maximum and other stationary points, such as $-(x^2-1)^2$ on $(-\tfrac12,2)$ at $x=0$.

**The case $\lambda_0=0$.** Then $u_c=u_\ell$ along the plan. It is optimal even without the implementability constraint, and so is its continuation for every debt $b_t$ under which it satisfies the date-$t$ constraint.

**Remark (nominal debt).** Suppose the government also owes a nominal amount $A_t>0$ at date $t$ and can raise the price level $p_t$ without any other effect on the constraints. Suppose also that at every positive real burden $A_t/p_t$ a strictly smaller positive burden can be reached and gives a strictly higher continuation value. Then no finite price level is optimal, and a date-$0$ plan with a finite $p_t$ is not time consistent.

**Further cases.** In the corresponding cash-in-advance monetary economy with initial nominal liabilities, the date-$t$ planner can gain in this way if the cash constraints and monetary policy permit the change of the price level, and then the date-$0$ plan is not time consistent. When do they permit it, and in which special cases is the plan time consistent? For the real economy, can the debt structure be extended to the singular cases $u_{cc}=u_{c\ell}$ or $S_t=0$?

## Expansion

- Write the Ramsey first-order conditions with a multiplier on implementability. The inherited debt enters them. So the equations of a date contain only the current state, the payment due at that date and the constant multiplier, and the allocation of the date is a function of these if the equations have only one solution. Strict concavity of $u$ does not ensure this, because the term with the multiplier need not be concave.
- Divide the conditions of date $0$ and of date $t$ by their multipliers and subtract. The same allocation satisfies both iff $(b_{t,j}-b_{0,t+j})(u_{cc}-u_{c\ell})=(1/\lambda_t-1/\lambda_0)(u_c-u_\ell)$. This is the displayed debt structure; the multiplier changes from date to date in general.
- The date-$t$ constraint is one linear equation for $\mu_t$, with the coefficient $S_t$.
- The old debt can be exchanged for the new one within the budget. For $t\ge1$ subtract from the constraint of date $t-1$ the constraint of date $t$, multiplied by $\beta$ and in expectation at $t-1$. This gives

    $$
    u_c\,(c_{t-1}-b_{t-1,0})-u_\ell\,(1-\ell_{t-1})=\mathbb{E}_{t-1}\sum_{j\ge0}\beta^{j+1}u_c(c_{t+j},\ell_{t+j})\,(b_{t-1,j+1}-b_{t,j}).
    $$

    The left side is what the government of date $t-1$ has left after spending and after the payment $b_{t-1,0}$, in units of marginal utility. It equals the value at date $t-1$ by which the remaining old debt exceeds the new debt. After the state of date $t$ is known, the two values need not differ by this amount.

## Depends on

- [Kydland-Prescott time inconsistency of optimal plans](kydland-prescott-time-inconsistency.md)

## Proof depends on

None.

## Sources

- Robert E. Lucas Jr. and Nancy L. Stokey, Optimal fiscal and monetary policy in an economy without capital, Journal of Monetary Economics 12(1), 55-93, 1983: [doi:10.1016/0304-3932(83)90049-1](https://doi.org/10.1016/0304-3932(83)90049-1)
