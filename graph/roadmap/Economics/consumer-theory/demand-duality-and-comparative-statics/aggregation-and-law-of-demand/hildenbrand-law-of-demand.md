# Hildenbrand's law of demand

If all households share one demand function obeying the weak axiom and the income density is nonincreasing, market demand obeys the law of demand: aggregate income effects reinforce, rather than offset, the substitution effects.

**Setting.** Let $f:\mathbb{R}^n_{++}\times[0,\bar m]\to\mathbb{R}^n_+$, $\bar m>0$, be continuous with $p\cdot f(p,m)=m$ (so $f(p,0)=0$), of class $C^1$ on $\mathbb{R}^n_{++}\times(0,\bar m]$ with derivatives bounded on compact price sets, and let $S(p,m)$ be its Slutsky matrix. Let $\rho$ be an absolutely continuous, nonincreasing probability density on $[0,\bar m]$, independent of prices, and

$$
F(p)=\int_0^{\bar m}f(p,m)\,\rho(m)\,dm .
$$

**Theorem (Hildenbrand 1983).**

1. If $f$ satisfies the weak axiom, then $F$ is monotone on $\mathbb{R}^n_{++}$.
2. If $v^{\top}S(p,m)v<0$ for all $(p,m)$ and all $v$ not proportional to $p$, then $F$ is strictly monotone.

The key identity is, for $v\in\mathbb{R}^n$,

$$
v^{\top}DF(p)v=\int_0^{\bar m}v^{\top}S\,v\,\rho\,dm-\frac12\bigl(v\cdot f(p,\bar m)\bigr)^2\rho(\bar m)+\frac12\int_0^{\bar m}\bigl(v\cdot f(p,m)\bigr)^2\rho'(m)\,dm .
$$

## Depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)
- [Kihlstrom-Mas-Colell-Sonnenschein weak-axiom theorem](../demand-systems-and-integrability/kms-weak-axiom-slutsky.md)

## Expansion

- Write $D_pf=S-(\partial_mf)f^{\top}$ and note $v^{\top}(\partial_mf)f^{\top}v=\tfrac12\partial_m(v\cdot f)^2$; integrate by parts using $f(p,0)=0$ to get the key identity.
- With $\rho'\le0$ the last two terms are nonpositive; the weak axiom makes $S$ negative semidefinite, giving part 1.
- For part 2 split $v=\alpha p+w$ with $w$ not proportional to $p$ or zero: if $w\ne0$ the Slutsky term is negative; if $v=\alpha p$ with $\alpha\ne0$ the income term equals $-\alpha^2\int_0^{\bar m}m\,\rho\,dm<0$.

## Sources

- [Hildenbrand (1983), On the law of demand, Econometrica 51](https://doi.org/10.2307/1912048)
