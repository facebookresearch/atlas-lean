# Oi optimal two-part tariff

Oi's analysis of two-part tariffs shows that a monopolist facing identical consumers should price usage at marginal cost and capture all surplus through the entry fee, while consumer heterogeneity pushes the optimal usage price above marginal cost.

**Setting.** A monopolist with constant marginal cost $c\ge 0$ offers a tariff $T(q)=A+pq$ for $q>0$ and $T(0)=0$. A consumer with continuously differentiable nonincreasing demand $x(p)$ has surplus $S(p)=\int_p^\infty x(s)\,ds$, assumed finite, and buys iff $S(p)\ge A$.

**Theorem (Oi 1971).** With $N\ge 1$ identical consumers, an optimal tariff is $p=c$ and $A=S(c)$; among the tariffs that the consumers accept, other usage prices can be optimal only where demand is the same as at $c$. If $S(c)=0$, every tariff without buyers is optimal too. With two types of equal mass and demands $x_1(p)<x_2(p)$ for every $p$, among tariffs that serve both types the optimal fee is $A=S_1(p)$, and every optimal usage price satisfies $p>c$.

**Proof.** With identical consumers, a tariff that they accept has $A\le S(p)$ and the profit $N\big(A+(p-c)x(p)\big)$. Maximizing over the fee at fixed $p$ gives $A=S(p)$ and profit $N\big(S(p)+(p-c)x(p)\big)$, which is total surplus and is maximized at $p=c$, with the value $NS(c)\ge0$. A tariff without buyers gives $0$. With two types, serving both requires $A\le S_1(p)\le S_2(p)$, and the fee binds at $S_1(p)$, so profit is

$$
\Pi(p)=2S_1(p)+(p-c)\big(x_1(p)+x_2(p)\big).
$$

For $p\le c$, $\Pi'(p)=x_2(p)-x_1(p)+(p-c)\big(x_1'(p)+x_2'(p)\big)$, where both terms are nonnegative and the first is positive. Hence $\Pi$ is strictly increasing on $[0,c]$, and no $p\le c$ is optimal.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Oi (1971), A Disneyland Dilemma: Two-Part Tariffs for a Mickey Mouse Monopoly, Quarterly Journal of Economics 85](https://doi.org/10.2307/1881841)
