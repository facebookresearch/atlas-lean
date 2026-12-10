# Superhedging duality in nondominated discrete-time models

In a [nondominated discrete-time market](nondominated-discrete-time-market.md) with model set $\mathcal P$ satisfying $\mathrm{NA}(\mathcal P)$, let $f : \Omega \to \mathbb R$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md). Since analytic sets are [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md), $f$ is $\mathcal F$-measurable, so $E_Q[f]$ is defined for every $Q \in \mathcal Q$. Its minimal superhedging price

$$\pi(f) = \inf\{x \in \mathbb R : x + H \bullet S_T + h g \ge f \ \mathcal P\text{-q.s. for some semistatic } (H, h)\}, \qquad \inf \emptyset = +\infty,$$

satisfies

$$\pi(f) = \sup_{Q \in \mathcal Q} E_Q[f] \in (-\infty, \infty],$$

and there is a semistatic strategy $(H, h)$ with $\pi(f) + H \bullet S_T + h g \ge f$ $\mathcal P$-q.s.

## Depends on

- [Analytic sets are universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md)
- [Nondominated discrete-time market and quasi-sure no-arbitrage](nondominated-discrete-time-market.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Fundamental theorems and superhedging duality with a weight function](main-theorems-with-a-weight-function.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)

## Proof

Take $\varphi = 1 + |g^1| + \cdots + |g^e| + |f|$ in the theorem with a weight function. Its second part gives $\pi(f) = \sup_{Q \in \mathcal Q_\varphi} E_Q[f]$ with an optimal semistatic strategy, and

$$\sup_{Q \in \mathcal Q_\varphi} E_Q[f] \le \sup_{Q \in \mathcal Q} E_Q[f]$$

because $\mathcal Q_\varphi \subseteq \mathcal Q$. Conversely, if $x + H \bullet S_T + h g \ge f$ $\mathcal P$-q.s., the inequality holds $Q$-a.s. for every $Q \in \mathcal Q$, so $E_Q[f] \le x$ by the bound under local martingale measures; hence $\sup_{Q \in \mathcal Q} E_Q[f] \le \pi(f)$. The source records this in its Remark 5.2.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.2, "Superhedging Theorem", proved in Sections 2–5 (Theorems 2.3, 3.4, 4.9 and 5.1).
