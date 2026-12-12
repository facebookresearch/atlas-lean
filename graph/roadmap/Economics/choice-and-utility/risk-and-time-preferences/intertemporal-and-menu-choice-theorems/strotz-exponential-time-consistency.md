# Strotz: time consistency requires exponential discounting

An agent who re-optimizes a consumption plan at every date keeps following the plan made earlier, for every utility and every budget, exactly when the discount function is exponential; any other discounting creates temptation to revise.

**Setting.** Time is continuous on a horizon $[0,\bar T]$ with $\bar T<\infty$. A cake of size $K_0>0$ is consumed at rate $c(s)\ge0$ with $\int_{t}^{\bar T}c(s)\,ds\le K_t$, the cake remaining at $t$. The instantaneous utility $u$ is continuously differentiable on $(0,\infty)$, strictly increasing and strictly concave with $u'(0^{+})=\infty$. The discount function $D:[0,\infty)\to(0,\infty)$ is continuous with $D(0)=1$. At date $t$ the agent maximizes

$$
\int_{t}^{\bar T}D(s-t)\,u(c(s))\,ds.
$$

The plans are time consistent if, for all $0\le t<t'<\bar T$, the restriction to $[t',\bar T]$ of the date-$t$ optimal plan is date-$t'$ optimal given $K_{t'}$.

**Theorem (Strotz 1955).** Optimal plans are time consistent for every such $u$, horizon and initial cake for which they exist if and only if $D(\tau)=e^{-\rho\tau}$ for some $\rho\in\mathbb{R}$.

**Remark.** The interior first-order condition gives $D(s-t)u'(c(s))=\lambda_t$, so the planned marginal rate of substitution between dates $s$ and $s'$ is $D(s'-t)/D(s-t)$. Consistency for all problems forces this ratio to be independent of $t$, so $D(a+h)=D(a)D(h)$; continuity and positivity then give the exponential form. The condition $u'(0^{+})=\infty$ does not ensure that an optimal plan exists: for $u(c)=c+1-e^{-\sqrt c}$ marginal utility stays above $1$ at large $c$. For the necessity part $u(c)=\sqrt c$ suffices, for which optimal plans always exist.

## Depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

None.

## Sources

- [Strotz (1955), Myopia and Inconsistency in Dynamic Utility Maximization, Review of Economic Studies 23](https://doi.org/10.2307/2295722)
