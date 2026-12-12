# Attar–Mariotti–Salanié nonexclusive market for lemons

When a privately informed seller of a divisible good can trade with several competing buyers at once, equilibrium aggregate trades reproduce Akerlof's competitive outcome: all units trade at one price equal to buyers' average value of what is traded.

**Setting.** A seller owns one unit of a divisible good and has type $i\in\{1,\dots,I\}$ with probability $m_i>0$; type $i$ values the good at $c_i$ per unit and buyers value it at $v_i$ per unit, with $c_1<c_2<\dots<c_I$ and $v_i>c_i$. At least two risk-neutral buyers simultaneously post menus of quantity–transfer pairs $(q,t)$; the seller then picks one pair from each menu, subject to total quantity at most $1$. Type $i$'s payoff is $\sum_k(t^k-c_iq^k)$ and buyer $k$'s is $v_iq^k-t^k$. Trade is nonexclusive: buyers cannot condition on trades with others. The solution concept is pure-strategy perfect Bayesian equilibrium.

**Theorem (Attar, Mariotti and Salanié 2011).** In every equilibrium, aggregate trades coincide with an Akerlof competitive outcome: there is a price $p$ such that every type with $c_i<p$ sells its whole unit, no type with $c_i>p$ trades, all units trade at unit price $p$, buyers earn zero expected profit, and

$$
p=\mathbb{E}\big[v_i\mid \text{type } i \text{ trades}\big],
$$

the expectation weighting each type by $m_i$ times its traded quantity.

## Expansion

- Show that any buyer can profitably skim the highest-quality traded units unless all trades occur at a single marginal price.
- Deduce from Bertrand-like undercutting that buyers' aggregate profit is zero, pinning the price at the average traded value.
- Show types are sorted by cost into full trade or no trade around $p$.

## Depends on

- [Akerlof market for lemons unraveling](akerlof-lemons-unraveling.md)

## Proof depends on

- [Akerlof market for lemons unraveling](akerlof-lemons-unraveling.md)

## Sources

- [Attar, Mariotti and Salanié (2011), Nonexclusive Competition in the Market for Lemons, Econometrica 79, 1869–1918](https://doi.org/10.3982/ecta8665)
