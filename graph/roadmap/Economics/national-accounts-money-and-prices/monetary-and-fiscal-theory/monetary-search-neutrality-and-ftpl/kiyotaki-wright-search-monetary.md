# Kiyotaki-Wright search-theoretic monetary steady states

In the indivisible-money search model there are nonmonetary, pure monetary and mixed steady states, and, in the pure monetary regime, the welfare-maximizing money share on the closed interval is positive exactly when $x<1/2$; in that region it rises as specialization increases.

**Setting.** A [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md) in continuous time with specialization $x\in(0,1)$, a fraction $M\in(0,1)$ of agents holding one unit of fiat money and the rest holding a commodity, meeting rate $\alpha>0$, discount rate $r>0$, consumption utility $u>0$ net of production cost. Assume equal carrying costs (normalized to zero) for fiat and commodities and independent directed want events between commodity holders, each of probability $x$; this is also the probability that a money holder wants the good of a seller it meets. Commodity holders barter on a double coincidence and accept money with probability $\Pi$; a symmetric steady state is a $\Pi\in[0,1]$ that is a best response to itself.

**Theorem (Kiyotaki and Wright 1993).**

1. The symmetric steady states are $\Pi=0$ (nonmonetary), $\Pi=1$ (pure monetary) and $\Pi=x$ (mixed).
2. In the pure monetary steady state, welfare (average flow utility) is proportional to

    $$
    W(M)=(1-M)\left(Mx+(1-M)x^2\right),
    $$

    which on $[0,1]$ is uniquely maximized at

    $$
    M^*=\max\left\{0,\ \frac{1-2x}{2(1-x)}\right\}.
    $$

Thus $M^*>0$ iff $x<1/2$, and $M^*$ is strictly decreasing in $x$ on $(0,1/2)$: more specialization (smaller $x$) calls for more money.

**Proof sketch.** Accepting money is strictly optimal iff $\Pi>x$, indifferent iff $\Pi=x$, which gives the three steady states. $W'(M)=x\left((1-2x)-2M(1-x)\right)$ is strictly decreasing in $M$, giving the maximizer.

## Depends on

- [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md)

## Proof depends on

None.

## Sources

- Nobuhiro Kiyotaki and Randall Wright, A search-theoretic approach to monetary economics, American Economic Review 83(1), 63-77, 1993; NBER working paper version titled Search for a Theory of Money (1990): [doi:10.3386/w3482](https://doi.org/10.3386/w3482)
