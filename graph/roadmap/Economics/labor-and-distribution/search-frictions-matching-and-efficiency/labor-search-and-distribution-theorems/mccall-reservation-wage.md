# McCall reservation-wage property of optimal job search

An infinitely lived searcher who faces independent wage offers and accepts ties accepts exactly the offers at or above a unique reservation wage, which rises strictly with unemployment income and weakly with mean-preserving spreads of the offer distribution.

**Setting.** Time is discrete with discount factor $\beta\in(0,1)$. Each period an unemployed worker receives income $b\in\mathbb{R}$ and one offer $w$ drawn independently from a distribution $F$ supported in $[0,B]$, $B<\infty$. An accepted offer pays $w$ forever; a rejected offer is lost. The value function solves

$$
V(w)=\max\left\{\frac{w}{1-\beta},\ b+\beta\int V(w')\,dF(w')\right\}.
$$

**Theorem (McCall 1970).** The optimal policy that resolves ties in favor of acceptance accepts $w$ if and only if $w\ge w^*$; either choice is optimal at equality. The unique real threshold satisfies

$$
w^*-b=\frac{\beta}{1-\beta}\int_{[0,B]}(w-w^*)_+\,dF(w).
$$

The reservation wage is strictly increasing in $b$, and if $G$ is a mean-preserving spread of $F$ then the reservation wage under $G$ is at least that under $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [McCall (1970), Economics of Information and Job Search, Quarterly Journal of Economics 84, 113](https://doi.org/10.2307/1879403)
