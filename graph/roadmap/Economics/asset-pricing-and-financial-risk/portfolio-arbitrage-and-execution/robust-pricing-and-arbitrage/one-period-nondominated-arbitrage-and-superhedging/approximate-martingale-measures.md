# Approximate martingale measures attaining the superhedging price

In a [one-period nondominated market](one-period-nondominated-market.md), assume $\mathrm{NA}(\mathcal P)$ and let $f$ be a real random variable whose superhedging price

$$\pi(f) = \inf\{x \in \mathbb R : x + H \cdot \Delta S \ge f\ \mathcal P\text{-q.s. for some } H \in \mathbb R^d\}$$

equals $0$. Then there are probability measures $R_n \lll \mathcal P$, $n \ge 1$, with $E_{R_n}[\Delta S] \to 0$ and $E_{R_n}[f] \to 0$.

## Depends on

- [One-period nondominated market](one-period-nondominated-market.md)

## Proof depends on

- [A probability with bounded density integrating countably many random variables](bounded-density-integrating-countably-many-variables.md)

## Expansion

The proof separates the origin strictly from a convex subset of $\mathbb R^{d+1}$ and uses the positive homogeneity $\pi(zf) = z \pi(f)$ for $z \ge 0$. A good expansion links a page for strict separation of a point from a convex set in Euclidean space.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 3.2, Lemma 3.5 and its proof (PDF pp. 15–16).
