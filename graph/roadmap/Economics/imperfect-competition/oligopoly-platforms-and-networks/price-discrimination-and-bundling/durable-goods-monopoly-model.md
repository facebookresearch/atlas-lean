# Durable-goods monopoly model

The durable-goods monopoly model studies a seller of a long-lived good facing forward-looking buyers who time their purchases, so that the seller competes with its own future prices. It underlies the Coase conjecture and the comparison of renting with selling.

**Setting.** Time is discrete, $t=0,1,\dots,T$ with $T\le\infty$, and seller and buyers discount by a common factor $\delta\in(0,1)$. A unit mass of buyers each wants at most one unit of a good that does not depreciate. A buyer of type $w\ge 0$ derives service value $w$ per period, so owning from period $t$ on is worth $w\sum_{s=t}^{T}\delta^{s-t}$ at $t$. Types have cumulative distribution $G$. The unit production cost is $c_t\ge 0$ in period $t$.

**Definition (selling and renting regimes).** Under *selling*, the monopolist posts prices $p_t$; a buyer who purchases in period $t$ obtains discounted payoff

$$
\delta^{t}\Big(w\sum_{s=t}^{T}\delta^{s-t}-p_t\Big),
$$

and each buyer chooses the purchase date maximizing it (or never buys). With *commitment* the seller announces the whole path $(p_t)$ at date $0$; without commitment it chooses each $p_t$ after observing past sales, and the solution concept is subgame-perfect equilibrium. Under *renting*, the seller posts per-period rental rates $r_t$ and a buyer uses the good in period $t$ iff $w\ge r_t$, so demand in each period is independent of other periods' rates. Finite-durability variants let a unit produced at $t$ deliver service only up to a given age.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Coase (1972), Durability and Monopoly, Journal of Law and Economics 15](https://doi.org/10.1086/466731)
