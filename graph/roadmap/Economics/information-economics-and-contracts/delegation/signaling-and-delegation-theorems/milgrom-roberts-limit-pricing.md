# Milgrom–Roberts limit pricing

An incumbent with private cost information may set a limit price below the monopoly level to signal low cost, yet in separating equilibria entry occurs exactly as under complete information; pooling equilibria can deter entry.

**Setting.** An incumbent has cost $c\in\{c_L,c_H\}$, $c_L<c_H$, with prior probability of $c_L$ in $(0,1)$. In period 1 it chooses output $q\ge0$ with profit $\pi_c(q)$, strictly concave with maximizer $m(c)$, and $m(c_L)>m(c_H)$; the marginal profit $\pi_c'(q)$ is strictly decreasing in $c$. A potential entrant observes $q$ and enters at a cost; entry is profitable against $c_H$ and unprofitable against $c_L$. In period 2 costs become known; the incumbent earns $M_c$ without entry and $D_c<M_c$ with entry, discounted by $\delta\in(0,1)$.

**Theorem (Milgrom and Roberts 1982).**

1. In every separating equilibrium the entrant enters if and only if the incumbent has cost $c_H$, as under complete information; the high-cost type chooses $m(c_H)$.
2. If $\pi_{c_H}(m(c_L))+\delta M_{c_H}>\pi_{c_H}(m(c_H))+\delta D_{c_H}$ and $M_{c_L}-D_{c_L}\le M_{c_H}-D_{c_H}$, then in every separating equilibrium $q_L>m(c_L)$. The extra gain comparison rules out $q_L<m(c_H)$ by single crossing; strict concavity and the high-cost incentive constraint rule out $q_L\in[m(c_H),m(c_L)]$.
3. For some parameter values there are pooling equilibria in which both types choose the same $q$ and entry does not occur, so entry is less likely than under complete information.

## Expansion

- Separation reveals cost, so the entrant's decision matches complete information.
- The high-cost type must not gain by mimicking: $\pi_{c_H}(q_L)+\delta M_{c_H}\le\pi_{c_H}(m(c_H))+\delta D_{c_H}$, which fails at $q_L=m(c_L)$ under the condition in part 2.
- Single crossing in cost lets the low-cost type separate at a higher output; pooling requires the entrant's prior-based expected profit to be negative.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Sources

- [Milgrom and Roberts (1982), Limit Pricing and Entry under Incomplete Information: An Equilibrium Analysis, Econometrica 50, 443–459](https://doi.org/10.2307/1912637)
