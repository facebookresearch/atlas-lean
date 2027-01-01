# Wilson information aggregation in first-price auctions

In a common-value first-price auction with conditionally independent signals that become fully informative at the top of their range, the equilibrium winning bid converges in probability to the true value as the number of bidders grows.

**Setting.** The common value $V$ takes finitely many values $v_1<\cdots<v_K$, each with positive probability. Given $V=v$, the signals $X_1,\dots,X_n$ are independent with a density $f(\cdot\mid v)$ on an interval $(\underline x,\bar x)$ that is positive there. The family has the strict monotone likelihood ratio property: $f(x\mid v)/f(x\mid v')$ is strictly increasing in $x$ whenever $v>v'$. For each $n\geq2$ let $b_n$ be the symmetric strictly increasing equilibrium bid function of the first-price auction with $n$ risk-neutral bidders.

**Theorem (Wilson 1977, in the form sharpened by Milgrom 1979).** Assume that for all $v'<v$ in the support,

$$ \lim_{x\uparrow\bar x}\frac{f(x\mid v')}{f(x\mid v)}=0. $$

Then for every $v$ in the support and every $\delta>0$,

$$ \lim_{n\to\infty}\Pr\Big(\big|\max_{i\leq n}b_n(X_i)-V\big|>\delta\;\Big|\;V=v\Big)=0. $$

This is the sufficiency half of the [Milgrom convergence theorem](milgrom-competitive-bidding-convergence.md): under the monotone likelihood ratio property the supremum in the improvement property is the limit at the upper end of the signal range.

## Expansion

- Show that the winning bid is $b_n(X_{(1)})$, where $X_{(1)}$ is the largest signal, and that $b_n(x)\leq\mathbb E[V\mid X_1=x,Y_n\leq x]$ with $Y_n$ the largest rival signal.
- Use the limiting likelihood-ratio condition to show that the posterior of $V$ given the largest signal concentrates on the true value as $n\to\infty$.
- Bound the equilibrium markdown $\mathbb E[V\mid X_1=x,Y_n=x]-b_n(x)$ and show it vanishes along the realized largest signal.

## Depends on

None.

## Proof depends on

- [Milgrom convergence theorem](milgrom-competitive-bidding-convergence.md)

## Sources

- R. Wilson, A Bidding Model of Perfect Competition, Review of Economic Studies 44(3) (1977) 511-518 (no verified link available).
- Related record (the necessary-and-sufficient refinement): P. R. Milgrom, A Convergence Theorem for Competitive Bidding with Differential Information, Econometrica 47(6) (1979) 1589-1598: [doi:10.2307/1914028](https://doi.org/10.2307/1914028).
