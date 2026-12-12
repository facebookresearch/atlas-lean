# Holmström–Milgrom multitask muted incentives

In the linear–exponential–normal multitask model, optimal commissions balance incentives across tasks through the cost Hessian and noise covariance; when an essential task is unmeasured and tasks are perfect substitutes in cost, a fixed wage is optimal.

**Setting.** The agent chooses $t=(t_1,\dots,t_m)\in\mathbb{R}^m_+$ at cost $C(t)$, strictly convex and twice differentiable. Signals are $x=t+\varepsilon$ with $\varepsilon\sim N(0,\Sigma)$, $\Sigma$ positive definite. The agent has CARA utility with risk aversion $r>0$; pay is linear, $w=\alpha^{\top}x+\beta$, so the certainty equivalent is $\beta+\alpha^{\top}t-C(t)-\frac{r}{2}\alpha^{\top}\Sigma\alpha$. The principal is risk neutral with concave differentiable benefit $B(t)$.

**Theorem (Holmström and Milgrom 1991).**

1. If the optimal linear contract induces effort $t^*$ in the interior of $\mathbb{R}^m_+$, then

$$
\alpha=\big(I+r\,\nabla^2C(t^*)\,\Sigma\big)^{-1}\nabla B(t^*).
$$

2. Let $m=2$ with only $t_1$ measured, $x=t_1+\varepsilon$, and $C(t)=c(t_1+t_2)$ with $c$ strictly convex and $c'(\bar t)=0$ for some $\bar t>0$. If $B(t_1,0)=0$ for all $t_1$ and $\max_{t_1+t_2=\bar t}B(t)>0$, then the fixed wage $\alpha=0$ is optimal, with the agent splitting total effort $\bar t$ as the principal prefers.

**Conventions.** In part 2 an indifferent agent breaks ties in the principal's favor.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Holmström and Milgrom (1991), Multitask Principal–Agent Analyses: Incentive Contracts, Asset Ownership, and Job Design, Journal of Law, Economics, and Organization 7, 24–52](https://doi.org/10.1093/jleo/7.special_issue.24)
