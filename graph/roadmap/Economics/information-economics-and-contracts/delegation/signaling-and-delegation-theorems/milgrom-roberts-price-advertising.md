# Milgrom–Roberts price and advertising signals of quality

When repeat purchases reward true quality, a high-quality firm can separate from a low-quality one through its price together with purely dissipative advertising, using advertising only when price distortion alone is a costlier way to deter imitation.

**Setting.** A firm of quality $q\in\{L,H\}$ chooses a first-period price $p$ in a compact interval and advertising $A\ge0$, which is pure expense. Consumers observe $(p,A)$, update, and buy; buyers learn quality on consumption, which determines repeat purchases. Let $\Pi_q(p)$ be type $q$'s total discounted profit, gross of advertising, when believed to be high quality at price $p$, continuous in $p$; let $\Pi_L^*$ be the low type's complete-information profit and $\underline{\Pi}_H$ the high type's best profit when believed low. Assume $\max_p\big[\Pi_H(p)-\max(0,\Pi_L(p)-\Pi_L^*)\big]>\underline{\Pi}_H$.

**Theorem (Milgrom and Roberts 1986).** A pair $(p,A)$ for the high type, with the low type at its complete-information choice, is a separating equilibrium outcome for suitable off-path beliefs if and only if

$$
\Pi_L(p)-A\le\Pi_L^*\quad\text{and}\quad\Pi_H(p)-A\ge\underline{\Pi}_H .
$$

The least-cost separating pair, which the intuitive criterion selects, takes

$$
p^\dagger\in\arg\max_p\big[\Pi_H(p)-\max(0,\Pi_L(p)-\Pi_L^*)\big],\qquad A^\dagger=\max\big(0,\Pi_L(p^\dagger)-\Pi_L^*\big),
$$

so advertising is positive exactly when deterring imitation by price alone is costlier than burning money.

## Expansion

- The low type's no-mimic and the high type's participation constraints characterize separating outcomes, supported by pessimistic off-path beliefs.
- Substituting the binding no-mimic constraint for $A$ reduces the least-cost problem to the stated maximization over price.
- With two types and single crossing in the cost of $(p,A)$, the intuitive criterion eliminates every other equilibrium outcome.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

- [Cho–Sobel D1 uniqueness in monotone signaling games](cho-sobel-d1-uniqueness.md)

## Sources

- [Milgrom and Roberts (1986), Price and Advertising Signals of Product Quality, Journal of Political Economy 94, 796–821](https://doi.org/10.1086/261408)
