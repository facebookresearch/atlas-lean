# Convergence rate of the k-double auction

With $m$ buyers and $m$ sellers having independent private values, every regular symmetric equilibrium of the $k$-double auction has misreports of order $1/m$, and its efficiency loss as a fraction of the maximal gains from trade is of order $1/m^2$.

**Setting.** Consider the [k-double auction](k-double-auction-model.md) with $m$ buyers, $m$ sellers and fixed $k\in[0,1]$. Buyers' values are independent draws from $F_1$ and sellers' costs are independent draws from $F_2$, both on $[0,1]$ with continuously differentiable densities bounded away from zero, all traders risk neutral. A regular symmetric equilibrium is one in which all buyers use a common strategy $\beta_m$ and all sellers a common strategy $\sigma_m$, both strictly increasing and differentiable on the relevant ranges, and in which trade occurs with positive probability. The last condition is needed: if all buyers bid $0$ and all sellers ask $1$, nobody can gain alone, and all gains from trade are lost for every $m$.

**Theorem (Rustichini, Satterthwaite and Williams 1994).** There is a constant $K$, depending on $F_1,F_2,k$ but not on $m$, such that every regular symmetric equilibrium satisfies

$$ |\beta_m(v)-v|\leq\frac Km,\qquad|\sigma_m(c)-c|\leq\frac Km $$

on the types that trade with positive probability, and the expected gains from trade lost relative to ex post efficient trade, divided by the expected ex post efficient gains, is at most $K/m^2$.

## Expansion

- Write each trader's first-order condition: away from ties, a marginal change of an offer moves the price only when it is one of the two bracketing offers. For a trader drawn at random from the $2m$ traders, before the values are drawn, this has probability $1/m$; in the first-order condition of a fixed type use the conditional probabilities of these two positions. A large change can move an offer into the bracketing position, so this is a statement about local derivatives.
- Deduce the $O(1/m)$ bound on misreports from the first-order conditions.
- Inefficient trades occur only among traders within $O(1/m)$ of the market-clearing price, an expected number $O(1)$ of traders each losing $O(1/m)$, although with small probability there are many such traders; total gains are of order $m$, giving the relative bound $O(1/m^2)$.

## Depends on

- [k-double auction](k-double-auction-model.md)

## Proof depends on

- [k-double auction](k-double-auction-model.md)

## Sources

- A. Rustichini, M. A. Satterthwaite and S. R. Williams, Convergence to Efficiency in a Simple Market with Incomplete Information, Econometrica 62(5) (1994) 1041-1063: [doi:10.2307/2951506](https://doi.org/10.2307/2951506).
