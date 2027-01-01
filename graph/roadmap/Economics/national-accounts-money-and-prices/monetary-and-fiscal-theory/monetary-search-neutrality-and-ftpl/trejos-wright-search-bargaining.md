# Trejos-Wright monetary search with bargaining

With indivisible money and divisible goods priced by bargaining, there is a unique monetary steady state with positive output; with buyer take-it-or-leave-it offers, output falls with impatience and is below the efficient level when agents are impatient enough.

**Setting.** A [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md) in continuous time: fraction $M\in(0,1)$ holds one unit of money, specialization $x\in(0,1]$ (the probability that a money holder who meets a producer wants the good), meeting rate $\alpha>0$, discount rate $r>0$. A buyer gets $u(q)$ from $q$ units and the seller bears cost $q$; $u(0)=0$, $u'>0$, $u''<0$, $u'(0)=\infty$, $u'(\infty)<1$. The efficient quantity $q^*$ solves $u'(q^*)=1$. Assume no double coincidence of wants, no carrying costs, and that a buyer makes a take-it-or-leave-it offer with acceptance at indifference. The proposition below is the one-sided-offer specialization of the Trejos–Wright meeting technology, not the paper's alternating-offer bargaining solution.

**Theorem (Trejos and Wright 1995).** The monetary steady state with $q>0$ exists and is unique, with $q=q^m(r)$ the solution of

$$
\frac{u(q)}{q}=1+\frac{r}{\alpha(1-M)x}.
$$

$q^m$ is strictly decreasing in $r$, and $q^m(r)<q^*$ iff $r>\bar r:=\alpha(1-M)x\left(u(q^*)/q^*-1\right)$. As $r\downarrow0$, $q^m(r)$ tends to the positive root $\hat q$ of $u(\hat q)=\hat q$, which exceeds $q^*$.

**Proof sketch.** Bellman equations $rV_m=\alpha(1-M)x(u(q)+V_g-V_m)$ and $rV_g=\alpha Mx(V_m-V_g-q)$ with the seller's indifference $q=V_m-V_g$ give $rq=\alpha(1-M)x(u(q)-q)$. By strict concavity and $u(0)=0$, $u(q)/q$ decreases strictly from $\infty$ to $u'(\infty)<1$.

## Depends on

- [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md)

## Proof depends on

- [Kiyotaki-Wright search-theoretic monetary steady states](kiyotaki-wright-search-monetary.md)

## Sources

- Alberto Trejos and Randall Wright, Search, bargaining, money, and prices, Journal of Political Economy 103(1), 118-141, 1995: [doi:10.1086/261978](https://doi.org/10.1086/261978)
