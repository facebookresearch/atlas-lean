# Milgrom convergence theorem

In large common-value first-price auctions with conditionally independent signals, the winning bid converges in probability to the true value for every value if and only if the signal has the improvement property: it can make any value arbitrarily more likely than any lower one.

**Setting.** The common value $V$ takes finitely many values $v_1<\cdots<v_K$, each with positive probability. Given $V=v$, signals $X_1,\dots,X_n$ are independent with a density $f(\cdot\mid v)$ positive on an interval $(\underline x,\bar x)$, and the family has the strict monotone likelihood ratio property. For each $n\geq2$ let $b_n$ be the symmetric strictly increasing equilibrium bid function of the first-price auction with $n$ risk-neutral bidders, and let $W_n=\max_{i\leq n}b_n(X_i)$ be the price.

**Theorem (Milgrom 1979).** The following are equivalent.

- For every $v$ in the support and every $\delta>0$, $\Pr(|W_n-V|>\delta\mid V=v)\to0$ as $n\to\infty$.
- (Improvement property) For all $v'<v$ in the support,

$$ \sup_{\underline x<x<\bar x}\frac{f(x\mid v)}{f(x\mid v')}=+\infty. $$

## Expansion

- Reduce convergence of the price to concentration of the posterior of $V$ given that the largest of $n$ signals equals its realized value.
- Show that under the improvement property the largest signal eventually rules out every value below the true one, and that competition drives bids to the conditional value.
- Conversely, if the likelihood ratio between some $v>v'$ is bounded, show that with probability bounded away from zero the price stays bounded away from $v$ when $V=v$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. R. Milgrom, A Convergence Theorem for Competitive Bidding with Differential Information, Econometrica 47(6) (1979) 1589-1598: [doi:10.2307/1914028](https://doi.org/10.2307/1914028).
