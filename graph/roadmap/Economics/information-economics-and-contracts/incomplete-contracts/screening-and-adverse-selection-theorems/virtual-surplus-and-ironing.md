# Virtual surplus and ironing

Virtual surplus is the surplus of a screening allocation net of the information rent that incentive compatibility forces the principal to leave; ironing repairs a non-monotone virtual valuation by flattening it on intervals, so that pointwise maximization again yields a monotone allocation.

**Setting.** Work in the [one-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md): types $\theta\in[\underline\theta,\overline\theta]$, distribution $F$ with continuous density $f>0$, agent payoff $u(q,\theta)-t$, cost $c(q)$. Since $f>0$, $F$ is a continuous strictly increasing bijection onto $[0,1]$ with inverse $F^{-1}$.

**Definition (Virtual surplus).** The virtual surplus of allocation $q$ at type $\theta$ is

$$
\Phi(q,\theta)=u(q,\theta)-c(q)-\frac{1-F(\theta)}{f(\theta)}\,u_\theta(q,\theta),
$$

where the subtracted term is the information rent and $\frac{1-F(\theta)}{f(\theta)}$ is the inverse hazard rate; the denominator is nonzero because $f>0$, and the ratio vanishes at $\theta=\overline\theta$. In the linear case $u(q,\theta)=\theta q$ the virtual valuation is

$$
\psi(\theta)=\theta-\frac{1-F(\theta)}{f(\theta)}.
$$

The distribution is regular if $\psi$ is nondecreasing; this holds when the hazard rate $f/(1-F)$ is nondecreasing on $[\underline\theta,\overline\theta)$.

**Definition (Ironing).** In quantile coordinates $s=F(\theta)\in[0,1]$ put

$$
J(s)=\int_0^s\psi(F^{-1}(r))\,dr,
$$

let $\bar J$ be the greatest convex function on $[0,1]$ with $\bar J\le J$ (the convex minorant), and define the ironed virtual valuation $\bar\psi(\theta)=\bar J'(F(\theta))$, the right derivative (left derivative at $s=1$). An ironing interval is a maximal interval of types on which $\bar J(F(\theta))<J(F(\theta))$; on it $\bar\psi$ is constant. The ironed virtual valuation is nondecreasing, and $\bar\psi=\psi$ when the distribution is regular.

**Remark (standard).** For an incentive-compatible mechanism with $U(\underline\theta)=0$, the principal's expected payoff equals $\int\Phi(q(\theta),\theta)f(\theta)\,d\theta$.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Proof depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Sources

- [Mussa and Rosen (1978), Monopoly and product quality, Journal of Economic Theory 18, 301–317](https://doi.org/10.1016/0022-0531(78)90085-6)
- [Maskin and Riley (1984), Monopoly with Incomplete Information, RAND Journal of Economics 15](https://doi.org/10.2307/2555674)
