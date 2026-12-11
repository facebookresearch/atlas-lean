# Lagrange duality for the superhedging price

In a [nondominated discrete-time market](nondominated-discrete-time-market.md) with model set $\mathcal P$ and options $g = (g^1, \dots, g^e)$ satisfying $\mathrm{NA}(\mathcal P)$, let $\mathcal Q'$ be the set of all martingale measures $Q$ for $(\mathcal F_t)$ with $Q \ll P$ for some $P \in \mathcal P$, not necessarily consistent with the option prices. For every [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) $f : \Omega \to \mathbb R$, the [minimal superhedging price](robust-superhedging-theorem.md) satisfies

$$\pi(f) = \inf_{h \in \mathbb R^e} \sup_{Q \in \mathcal Q'} E_Q[f - h g],$$

with $E_Q[\cdot]$ defined with the convention $\infty - \infty = -\infty$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](nondominated-discrete-time-market.md)
- [Superhedging duality in nondominated discrete-time models](robust-superhedging-theorem.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Superhedging duality in nondominated discrete-time models](robust-superhedging-theorem.md)
- [Sums of upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/sums-of-upper-semianalytic-functions.md)

## Proof

Write $\pi_0$ for the superhedging price in the market with the same stocks and no options. By the definitions, $x + H \bullet S_T + h g \ge f$ $\mathcal P$-q.s. holds exactly when $x + H \bullet S_T \ge f - h g$ $\mathcal P$-q.s., so $\pi(f) = \inf_{h \in \mathbb R^e} \pi_0(f - h g)$. The stock-only market satisfies $\mathrm{NA}(\mathcal P)$, which is the case $h = 0$ of the condition for the market with options, and its consistent martingale measures are exactly $\mathcal Q'$. For each $h$, $-h g$ is Borel and real-valued, so $f - h g$ is upper semianalytic by the linked page. The superhedging duality for the stock-only market gives $\pi_0(f - h g) = \sup_{Q \in \mathcal Q'} E_Q[f - h g]$, and taking the infimum over $h$ gives the claim.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.2, Remark 1.3 (PDF p. 7), stated there as a consequence of the Superhedging Theorem without a written proof.
