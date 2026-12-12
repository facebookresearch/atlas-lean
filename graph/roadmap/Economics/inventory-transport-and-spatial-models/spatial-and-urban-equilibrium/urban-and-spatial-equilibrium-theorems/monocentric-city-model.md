# Monocentric city model

The monocentric city is the land-use model in which identical households commute to a single central business district, trade off lot size against a composite good and commuting cost, and land goes to the highest bidder so that utility is equal everywhere.

**Setting.** Locations are distances $x\ge 0$ from a central business district (CBD) at $x=0$. Land available at distance $x$ has density $L(x)>0$ (for a disc city $L(x)=2\pi x$ for $x>0$). A household earns income $Y>0$ and pays commuting cost $T(x)$ with $T(0)=0$, $T$ continuous and strictly increasing, and $T(x)<Y$ on the relevant range. Preferences $U(z,s)$ over a composite good $z>0$ (price $1$) and lot size $s>0$ are continuous, strictly increasing and strictly quasiconcave, and both goods are essential. Land not used for housing earns the agricultural rent $R_A\ge 0$.

**Definition (bid rent).** For a utility level $u$, let $Z(s,u)=\inf\{z>0:U(z,s)\ge u\}$, with $Z(s,u)=+\infty$ if the target is unattainable at lot size $s$. Define

$$
\psi(x,u)=\sup_{s>0}\frac{Y-T(x)-Z(s,u)}{s}.
$$

Where the supremum is attained at an admissible bundle, write $s(x,u)$ for its bid-max lot size. The occupied part of a closed-city equilibrium requires such a maximizing bundle with positive consumption.

**Definition (closed-city equilibrium, absentee landlords).** Given population $N>0$, an equilibrium is a utility level $u^*$, a land-rent curve $R$, a household density $n$ and a boundary $x_f>0$ such that

$$
R(x)=\max\{\psi(x,u^*),R_A\},\qquad \psi(x_f,u^*)=R_A,\qquad n(x)=\frac{L(x)}{s(x,u^*)}\ \text{for}\ 0\le x\le x_f,\qquad \int_0^{x_f}\frac{L(x)}{s(x,u^*)}\,dx=N .
$$

Households live only on $[0,x_f]$ and every resident attains $u^*$. In the open-city variant $u^*$ is fixed exogenously and $N$ is endogenous.

## Depends on

None.

## Proof depends on

None.

## Sources

- Fujita, M. (1989). Urban Economic Theory: Land Use and City Size. Cambridge University Press. [doi:10.1017/cbo9780511625862](https://doi.org/10.1017/cbo9780511625862)
