# Burdett-Judd equilibrium price dispersion

Identical sellers facing identical consumers can sustain a continuous distribution of prices when consumers sometimes observe one price and sometimes two, and with costly nonsequential search such dispersed equilibria coexist with a monopoly-price equilibrium.

**Setting.** A continuum of firms with constant marginal cost $c$; consumers with unit demand and reservation value $v>c$. Each consumer observes exactly one price with probability $q_1\in(0,1)$ and exactly two independent prices otherwise, and buys at the lowest observed price if it is at most $v$.

**Theorem (Burdett and Judd 1983).** (a) For given $q_1\in(0,1)$ the unique equilibrium price distribution is

$$
F(p)=1-\frac{q_1}{2(1-q_1)}\cdot\frac{v-p}{p-c},\qquad \underline p\le p\le v,
$$

with $\underline p=c+q_1(v-c)/(2-q_1)$; if $q_1=1$ every firm charges $v$, and as $q_1\to 0$ the distribution concentrates at $c$.

(b) When the first quote is free and consumers choose, before they see any price, how many further prices to sample at a positive cost per quote, a monopoly-price equilibrium with $q_1=1$ always exists, and for sufficiently small search cost there are also equilibria with price dispersion.

## Depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Proof depends on

None.

## Expansion

- Profit at price $p$ is $(p-c)[q_1+2(1-q_1)(1-F(p))]$ per unit measure; an atom would be undercut, and a firm just below a gap could raise its price across the gap without losing demand.
- Equating profit on the support with the profit $(p-c)q_1$ at $p=v$ gives the formula for $F$ and $\underline p$.
- If all consumers sample one price, the formula for $F$ does not apply: every firm charges $v$ and no consumer gains from a second quote, so $q_1=1$ is self-confirming.
- With dispersion, the gain from a second quote is continuous in $q_1$ and vanishes at both ends, so small search costs yield interior fixed points. Further quotes add less than the second one, so nobody takes more than two.

## Sources

- Kenneth Burdett and Kenneth L. Judd, Equilibrium price dispersion, Econometrica 51(4) (1983), 955-969: [doi:10.2307/1912045](https://doi.org/10.2307/1912045)
