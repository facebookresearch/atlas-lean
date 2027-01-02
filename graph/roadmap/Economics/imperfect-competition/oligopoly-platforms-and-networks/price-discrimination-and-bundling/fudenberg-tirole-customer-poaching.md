# Fudenberg-Tirole customer poaching

Fudenberg and Tirole show that when duopolists can price on purchase history, each firm offers the rival's past customers a lower price than its own, some consumers inefficiently switch suppliers, and welfare falls relative to uniform pricing.

**Setting.** Take the behavior-based pricing duopoly with consumers uniform on $[0,1]$, transport rate $t>0$, zero cost and discount factor $\delta\in(0,1]$, and consider its symmetric equilibrium, in which period-1 demand splits at $\frac12$.

**Theorem (Fudenberg and Tirole 2000).** In period 2 each firm charges its own past customers $\alpha=\frac{2t}{3}$ and the rival's past customers $\beta=\frac t3$. Consumers in $(\frac13,\frac12)$ switch from $A$ to $B$ and those in $(\frac12,\frac23)$ switch from $B$ to $A$; the consumers at $\frac13$ and $\frac23$ are indifferent in period 2, the one at $\frac12$ is indifferent in period 1, and they form a null set. Under the uniform-pricing benchmark almost no consumer switches, so total welfare is strictly lower with behavior-based pricing, by the extra transport cost of the switchers.

## Expansion

- On $A$'s turf $[0,\frac12]$, the consumer indifferent between staying and switching is at $\hat x=(\beta_B-\alpha_A+t)/(2t)$.
- $A$ maximizes $\alpha_A\hat x$ and $B$ maximizes $\beta_B(\frac12-\hat x)$; the first-order conditions give $\alpha=2t/3$, $\beta=t/3$, and $\hat x=\frac13$.
- Solve period 1 with forward-looking consumers, whose period-1 choices anticipate the poaching offers, and confirm the symmetric split at $\frac12$.
- Compare welfare: total surplus differs only in transport costs, and the switchers travel farther in period 2.

## Depends on

- [Behavior-based pricing duopoly](behavior-based-pricing-duopoly.md)

## Proof depends on

- [Behavior-based pricing duopoly](behavior-based-pricing-duopoly.md)

## Sources

- [Fudenberg and Tirole (2000), Customer Poaching and Brand Switching, RAND Journal of Economics 31](https://doi.org/10.2307/2696352)
