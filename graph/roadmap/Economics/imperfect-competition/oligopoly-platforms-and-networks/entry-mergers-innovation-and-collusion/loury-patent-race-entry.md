# Loury market structure and innovation

In a memoryless patent race with lump-sum R&D outlays, rivals' research is locally a strategic substitute at symmetric profiles with at least two firms, and symmetric equilibrium investment per firm falls as the number of firms rises, and free entry that brings profit exactly to zero dissipates the entire expected value of the prize.

**Setting.** The lump-sum stochastic patent race with $n\ge 2$ firms, prize $V>0$, rate $r>0$, and $h$ twice differentiable, strictly increasing, strictly concave, $h(0)=0$. Firm $i$'s payoff is

$$
\Pi_i=\frac{V\,h(x_i)}{r+h(x_i)+a_i}-x_i ,\qquad a_i=\sum_{j\ne i}h(x_j).
$$

Assume a unique symmetric interior equilibrium $x(n)$ at which each firm's second-order condition holds strictly.

**Theorem (Loury 1979).** (a) $x(n)$ is strictly decreasing in $n$ (treating $n$ as continuous). (b) If entry is free and $n^e$ satisfies $\Pi(x(n^e))=0$, then

$$
n^e\,x(n^e)=V\,\frac{n^eh(x(n^e))}{r+n^eh(x(n^e))},
$$

so total expected R&D outlays equal the expected discounted prize and the race's net value is zero, whereas a planner choosing $(n,x)$ attains strictly positive net value. The zero-profit condition is a hypothesis and need not be attained: since $h$ is strictly concave and spending nothing is allowed, profit at an interior optimum is strictly positive for every finite $n$, so dissipation is then complete only in the limit of many firms.

## Depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Proof depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Expansion

- The first-order condition is $Vh'(x)(r+a)=(r+h(x)+a)^2$.
- Its derivative in $a$ has the sign of $h(x)-r-a$; at a symmetric profile $a=(n-1)h$, so the sign is that of $-r-(n-2)h<0$: strategic substitutes.
- Raising $n$ raises $a$ at fixed $x$; with the strict second-order condition, the implicit function theorem gives $x'(n)<0$.
- Zero profit gives (b) directly; a single firm with small $x>0$ earns positive net value because $h'(0^+)V/r>1$ or $h$ is strictly increasing with $V$ large enough, making the planner's value positive.

## Sources

- Glenn C. Loury, Market structure and innovation, Quarterly Journal of Economics 93(3) (1979), 395-410: [doi:10.2307/1883165](https://doi.org/10.2307/1883165)
