# Varian model of sales

With informed consumers who buy at the lowest price and uninformed consumers spread over stores, no pure-strategy price equilibrium exists; the unique symmetric equilibrium is an atomless price distribution, interpreted as random sales, and free entry, with the number of firms treated as continuous, a fixed cost $k>0$ and $(v-c)(1-\lambda)/k\ge2$, drives expected profit to zero.

**Setting.** The clearinghouse game with $n\ge 2$ firms, marginal cost $c$, reservation value $v>c$, shopper share $\lambda\in(0,1)$ and captive share $(1-\lambda)/n$ per firm; each firm also bears a fixed cost $k\ge 0$.

**Theorem (Varian 1980).** There is no pure-strategy equilibrium. The unique symmetric equilibrium is the atomless distribution

$$
F(p)=1-\Big(\frac{(1-\lambda)(v-p)}{n\lambda(p-c)}\Big)^{1/(n-1)},\qquad \underline p\le p\le v,
$$

with $\underline p=c+(1-\lambda)(v-c)/(1-\lambda+n\lambda)$ and expected profit $(v-c)(1-\lambda)/n-k$. In the continuous relaxation with $k>0$, if $(v-c)(1-\lambda)/k\ge2$ the zero-expected-profit firm count is $n=(v-c)(1-\lambda)/k$. Integer entry uses a no-profitable-additional-entry condition, and counts below two require a separate monopoly or no-entry analysis.

## Depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Proof depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Expansion

- A common price above $c$ is undercut to capture the shoppers, and price $c$ is beaten by charging $v$ to captives, so no pure equilibrium exists.
- Atoms are ruled out because a firm would shift mass slightly below to win ties; the upper bound is $v$ since the highest price sells only to captives.
- Indifference $(p-c)[(1-\lambda)/n+\lambda(1-F(p))^{n-1}]=(v-c)(1-\lambda)/n$ gives $F$, and $F(\underline p)=0$ gives $\underline p$.
- For $k>0$ and $(v-c)(1-\lambda)/k\ge2$, zero expected profit determines $n$ under free entry in the continuous relaxation; for $k=0$ profits are positive at every finite $n$; with an integer number of firms the last entrant can earn a positive net profit.

## Sources

- Hal R. Varian, A model of sales, American Economic Review 70(4) (1980), 651-659. Reprint record: [A Model of Sales, in Variants in Economic Theory (2000), 187-201](https://doi.org/10.4337/9781782543626.00016)
