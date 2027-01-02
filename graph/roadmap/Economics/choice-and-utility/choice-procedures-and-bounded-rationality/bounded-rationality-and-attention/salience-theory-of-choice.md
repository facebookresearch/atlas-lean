# Bordalo–Gennaioli–Shleifer salience theory of choice under risk

In salience theory a local thinker overweights the states where lotteries differ most; this makes her risk seeking when a lottery's upside is salient and risk averse when its downside is salient, as for low- versus high-probability gains.

**Setting.** A lottery $L=(G,p;0,1-p)$ with $G>0$, $p\in(0,1)$ is compared with the sure amount $m=pG$. States are $s_1$ (probability $p$, payoffs $(G,m)$) and $s_2$ (probability $1-p$, payoffs $(0,m)$). The salience function is $\sigma(x,y)=|x-y|/(|x|+|y|+\theta)$ with $\theta>0$; it satisfies ordering and diminishing sensitivity. The more salient state gets weight factor $1$, the other $\delta\in(0,1)$; equal salience gives equal factors. Decision weights are the normalized products of probabilities and factors, and value is linear in payoffs.

**Theorem (Bordalo, Gennaioli and Shleifer 2012).** If $\sigma(G,m)>\sigma(0,m)$ (upside salient), then

$$
V(L)=\frac{pG}{p+(1-p)\delta}>m ,
$$

so the local thinker prefers the risky lottery. If $\sigma(G,m)<\sigma(0,m)$ (downside salient), then $V(L)=pG\delta/(p\delta+1-p)<m$. For fixed $G$, the upside is salient for all sufficiently small $p$ and the downside for all $p$ sufficiently close to $1$.

**Proof.** The value formulas follow from the weights $p/(p+(1-p)\delta)$ and $p\delta/(p\delta+1-p)$; the inequalities reduce to $p+(1-p)\delta<1$ and $p\delta+1-p>\delta$, true as $\delta<1$, $p<1$. As $p\to0$, $\sigma(G,m)\to G/(G+\theta)>0=\lim\sigma(0,m)$; as $p\to1$, $\sigma(G,m)\to0<G/(G+\theta)=\lim\sigma(0,m)$.

**Remark.** BGS also derive common-consequence and common-ratio Allais effects and preference reversals from salience.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Salience Theory of Choice Under Risk](https://doi.org/10.1093/qje/qjs018) — Bordalo, P., Gennaioli, N. and Shleifer, A. (2012), The Quarterly Journal of Economics 127, 1243–1285.
