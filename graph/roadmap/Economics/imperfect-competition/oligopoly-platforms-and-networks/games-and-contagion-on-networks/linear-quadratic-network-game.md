# Linear-quadratic network game

A simultaneous-move game in which players sit on a weighted network, choose nonnegative effort levels, and each player's payoff is quadratic in own effort with a bilateral complementarity term proportional to the link weight and the neighbour's effort.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 2$ be a finite set of players. A network is an $n\times n$ matrix $G=(g_{ij})$ with $g_{ij}\ge 0$ for all $i,j$ and $g_{ii}=0$; it may be directed and weighted. Fix parameters $\alpha>0$ and $\lambda\ge 0$.

**Definition (linear-quadratic network game).** The game $\Gamma(G,\alpha,\lambda)$ has strategy sets $X_i=[0,\infty)$ and payoffs

$$
u_i(x)=\alpha x_i-\tfrac12 x_i^2+\lambda\sum_{j=1}^{n} g_{ij}x_i x_j,\qquad x=(x_1,\dots,x_n)\in[0,\infty)^n .
$$

Since $u_i$ is strictly concave in $x_i$, the best response of player $i$ is unique and equals

$$
\mathrm{BR}_i(x_{-i})=\max\Big\{0,\ \alpha+\lambda\sum_{j} g_{ij}x_j\Big\}.
$$

A Nash equilibrium is a profile $x^*$ with $x_i^*=\mathrm{BR}_i(x_{-i}^*)$ for every $i$; it is interior if $x_i^*>0$ for all $i$.

**Conventions.** The own-concavity coefficient is normalised to one; the general form $\alpha x_i-\tfrac{\beta}{2}x_i^2+\lambda\sum_j g_{ij}x_ix_j$ with $\beta>0$ reduces to this one by dividing by $\beta$ and replacing $(\alpha,\lambda)$ with $(\alpha/\beta,\lambda/\beta)$. A negative $\lambda$ would model strategic substitutes; this page fixes $\lambda\ge 0$ (complements).

## Depends on

None.

## Proof depends on

None.

## Sources

- Ballester, C., Calvó-Armengol, A. and Zenou, Y. (2006). Who's who in networks. Wanted: the key player. Econometrica 74(5), 1403–1417. [doi:10.1111/j.1468-0262.2006.00709.x](https://doi.org/10.1111/j.1468-0262.2006.00709.x)
- Bramoullé, Y. and Kranton, R. (2007). Public goods in networks. Journal of Economic Theory 135(1), 478–494. [doi:10.1016/j.jet.2006.06.006](https://doi.org/10.1016/j.jet.2006.06.006) (related network public-goods specification)
