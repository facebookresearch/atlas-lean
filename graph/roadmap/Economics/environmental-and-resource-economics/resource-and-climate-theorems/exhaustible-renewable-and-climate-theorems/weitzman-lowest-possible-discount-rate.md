# Weitzman far-future discounting at the lowest possible rate

When the constant future discount rate is uncertain, the certainty-equivalent discount factor averages discount factors, and the implied certainty-equivalent rates decline with the horizon to the lowest possible rate.

**Setting.** The discount rate is a random variable $r\ge0$ with essential infimum $r_{\min}\ge0$, so $\Pr(r\le r_{\min}+\epsilon)>0$ for every $\epsilon>0$. For $t>0$ define

$$
A(t)=\mathbb{E}\left[e^{-rt}\right],\qquad R(t)=-\frac{\ln A(t)}{t},\qquad \hat R(t)=-\frac{A'(t)}{A(t)}.
$$

**Theorem (Weitzman 1998).** The forward rate satisfies $\hat R'(t)=-\operatorname{Var}_t(r)\le0$, where $\operatorname{Var}_t$ is the variance under the probability weights proportional to $e^{-rt}$, so $\hat R$ is nonincreasing and strictly decreasing unless $r$ is almost surely constant. The average rate $R(t)$ is nonincreasing, and

$$
\lim_{t\to\infty}R(t)=\lim_{t\to\infty}\hat R(t)=r_{\min}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [Weitzman (1998), Why the Far-Distant Future Should Be Discounted at Its Lowest Possible Rate, Journal of Environmental Economics and Management 36, 201-208](https://doi.org/10.1006/jeem.1998.1052)
