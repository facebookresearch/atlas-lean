# Grossman-Helpman quality ladders steady state

With a continuum of quality ladders, Bertrand limit pricing by leaders and free entry into research, the economy has a unique steady state with constant innovation intensity, and utility grows at that intensity times the log quality step.

**Setting.** Consider a quality-ladder economy on the continuum $J=[0,1]$ with quality step $\lambda>1$, positive initial qualities with integrable logarithm, and the exact law of large numbers across lines as a convention. Labor $L>0$ is supplied inelastically; one unit of output of any quality needs one unit of labor, and innovation intensity $\iota$ in a line requires $a\iota$ units of research labor, $a>0$. The leader sells at the limit price $\lambda w$. Preferences are $\int_0^\infty e^{-\rho t}\log D_t\,dt$, $\rho>0$, with $\log D_t=\int_0^1\log\big(q_{j,t}d_{j,t}\big)\,dj$. Normalize the wage to $w=1$.

**Theorem (Grossman and Helpman 1991).** If $(\lambda-1)L>a\rho$, there is a unique steady state with positive research, in which expenditure is constant, the interest rate equals $\rho$, and

$$
\iota=\Big(1-\frac{1}{\lambda}\Big)\frac{L}{a}-\frac{\rho}{\lambda}.
$$

The utility index grows at rate

$$
\frac{d}{dt}\log D_t=\iota\log\lambda,
$$

which is increasing in $L$, decreasing in $a$ and decreasing in $\rho$. If $(\lambda-1)L\le a\rho$, the unique steady state has $\iota=0$.

## Depends on

- [Quality-ladder creative-destruction economy](quality-ladder-economy.md)

## Proof depends on

None.

## Expansion

- Limit pricing gives each leader quantity $E/\lambda$ and profit $(1-1/\lambda)E$ for expenditure $E$; the value of leadership is $(1-1/\lambda)E/(\rho+\iota)$ when $E$ is constant.
- Free entry equates this value to $a$, and the labor market requires $a\iota+E/\lambda=L$; eliminating $E$ gives the displayed intensity.
- Each innovation raises log quality in its line by $\log\lambda$ and arrivals across lines average out on the continuum, which gives the growth rate of $\log D_t$.

## Sources

- [Grossman and Helpman, Quality ladders in the theory of growth, Review of Economic Studies 58 (1991)](https://ideas.repec.org/a/oup/restud/v58y1991i1p43-61..html)
