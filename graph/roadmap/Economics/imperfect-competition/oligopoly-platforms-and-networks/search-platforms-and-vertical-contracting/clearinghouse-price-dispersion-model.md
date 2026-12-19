# Clearinghouse model of price dispersion

In a clearinghouse model identical sellers post prices to a population split into informed shoppers, who buy at the lowest posted price, and captive buyers, who each buy from a single seller, so that sellers trade off surplus extraction against winning the shoppers.

**Setting.** There are $n\ge 2$ firms with common constant marginal cost $c\ge 0$ and a unit mass of consumers with unit demand and common reservation value $v>c$. A fraction $\lambda\in(0,1)$ are shoppers; the remaining $1-\lambda$ are captive and are spread evenly, $(1-\lambda)/n$ per firm.

**Definition (Clearinghouse game).** Firms choose prices $p_i\in[c,v]$, possibly by mixed strategies with distribution functions $F_i$. If $p_i$ is the lowest price and $m\ge 1$ firms tie at it, firm $i$ earns

$$
\pi_i(p)=(p_i-c)\Big(\frac{1-\lambda}{n}+\frac{\lambda}{m}\Big);
$$

otherwise

$$
\pi_i(p)=(p_i-c)\,\frac{1-\lambda}{n}.
$$

A price above $v$ sells nothing.

**Variants.** In the model of sales, captive buyers are uninformed, firms bear a fixed cost and $n$ is set by free entry. In sequential-search versions, captive buyers search at a cost instead of being assigned. In noisy-search versions, each buyer observes a random number of prices.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hal R. Varian, A model of sales, American Economic Review 70(4) (1980), 651-659; reprint record: [A Model of Sales, in Variants in Economic Theory (2000), 187-201](https://doi.org/10.4337/9781782543626.00016)
- Related noisy-search model: Kenneth Burdett and Kenneth L. Judd, Equilibrium price dispersion, Econometrica 51(4) (1983), 955-969: [doi:10.2307/1912045](https://doi.org/10.2307/1912045)
- Related sequential-search counterpart: Asher Wolinsky, True monopolistic competition as a result of imperfect information, Quarterly Journal of Economics 101(3) (1986), 493-511: [doi:10.2307/1885694](https://doi.org/10.2307/1885694)
