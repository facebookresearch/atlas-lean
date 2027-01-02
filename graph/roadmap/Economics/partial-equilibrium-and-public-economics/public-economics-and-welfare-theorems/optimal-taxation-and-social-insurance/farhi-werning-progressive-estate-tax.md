# Farhi-Werning optimal progressive estate subsidies

When parents are altruistic and the planner values children beyond the weight parents give them, the efficient estate tax is a subsidy at every interior bequest level chosen in equilibrium, and the marginal subsidy shrinks as parental consumption rises.

**Setting.** Two generations. A parent with privately known productivity $\theta\in\Theta$, $\Theta\subset(0,\infty)$ finite, chooses labor income $y$, consumption $c_0$ and bequest $k$; the child consumes $c_1=Rk$, $R>0$. Parent utility is $u(c_0)-v(y/\theta)+\beta u(c_1)$, $\beta\in(0,1)$, with $u$ strictly increasing and strictly concave and $v$ strictly increasing and convex. The planner maximizes the expectation of $u(c_0)-v(y/\theta)+\beta u(c_1)+\nu\,u(c_1)$ with $\nu>0$, the extra weight on children, subject to resources and incentive compatibility in $\theta$. Implementation is by a labor-income tax and a nonlinear estate tax $T_k(k)$ with marginal rate $T_k^{\prime}$.

**Theorem (Farhi and Werning 2010).** At an interior constrained-efficient allocation, with $c_0$ increasing in $\theta$, implemented as above with $u$ and $T_k$ differentiable and a positive multiplier on resources:

1. the marginal estate tax is negative, $T_k^{\prime}(k)<0$, at every interior bequest level chosen in equilibrium;
2. the marginal subsidy $-T_k^{\prime}$ is strictly decreasing in parental consumption $c_0$, so the estate tax is progressive.

## Expansion

- Let $\lambda>0$ be the common resource multiplier. Holding each reported bundle's composite utility $u(c_0)+\beta u(c_1)$ fixed preserves all incentive comparisons. With multiplier $\xi$ on that utility, the planner's conditions are $\xi u'(c_0)=\lambda$ and $(\beta\xi+\nu)u'(c_1)=\lambda/R$.
- In the private budget, a gross bequest $k$ costs $k+T_k(k)$. The private Euler condition gives $1+T_k'(k)=\beta R u'(c_1)/u'(c_0)=\beta/(\beta+\nu u'(c_0)/\lambda)$ at each interior implemented bequest.
- Show $T_k^{\prime}<0$ from $\nu>0$ and that the wedge declines with $c_0$ by concavity of $u$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Farhi and Werning (2010), Progressive estate taxation, Quarterly Journal of Economics: [doi:10.1162/qjec.2010.125.2.635](https://doi.org/10.1162/qjec.2010.125.2.635)
