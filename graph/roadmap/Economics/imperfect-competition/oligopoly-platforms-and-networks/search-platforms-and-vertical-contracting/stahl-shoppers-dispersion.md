# Stahl oligopoly pricing with sequential search

When some consumers know all prices and the rest search sequentially at a cost, oligopolists randomize prices: the unique symmetric equilibrium is an atomless price distribution that collapses to marginal cost when everyone shops and to the monopoly price when nobody does.

**Setting.** $n\ge 2$ firms with constant marginal cost $c$; each consumer has downward-sloping demand $D(p)$ with a unique monopoly price $p^m$. A fraction $\mu\in(0,1)$ are shoppers who buy at the lowest price. The others observe one price free and pay $s>0$ for each additional sequential search.

**Theorem (Stahl 1989).** There is no pure-strategy equilibrium. There is a unique symmetric equilibrium; its price distribution $F_\mu$ is continuous with support $[\underline p,\rho]$, where

$$
\rho=\min\{p^m,r\},
$$

$r$ is the searchers' reservation price, and searchers buy at the first firm visited. Moreover $F_\mu$ converges weakly to the point mass at $c$ as $\mu\to 1$ and to the point mass at $p^m$ as $\mu\to 0$.

## Depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Proof depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Expansion

- A common price above $c$ is undercut to win the shoppers; price $c$ is beaten by selling only to captive searchers at a higher price.
- In a symmetric mixed equilibrium searchers never search beyond the first firm when all prices lie below $r$, which pins the upper bound at $\min\{p^m,r\}$.
- Profit indifference across the support gives $F_\mu$ in closed form; atoms are ruled out by undercutting.
- The reservation price $r$ solves the searchers' indifference condition given $F_\mu$, closing the fixed point and giving the limits.

## Sources

- Dale O. Stahl II, Oligopolistic pricing with sequential consumer search, American Economic Review 79(4) (1989), 700-712.
- Related later paper by the same author: [Oligopolistic pricing with heterogeneous consumer search, International Journal of Industrial Organization 14 (1996), 243-268](https://doi.org/10.1016/0167-7187(94)00474-9)
