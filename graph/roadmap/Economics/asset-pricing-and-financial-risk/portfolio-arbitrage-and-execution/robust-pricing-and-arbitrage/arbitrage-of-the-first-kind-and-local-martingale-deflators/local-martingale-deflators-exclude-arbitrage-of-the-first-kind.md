# Local martingale deflators exclude arbitrage of the first kind

In a [semimartingale market with nonnegative wealth processes](semimartingale-market-and-arbitrage-of-the-first-kind.md), if an equivalent local martingale deflator exists, then condition $\mathrm{NA}_1$ holds.

## Depends on

- [Semimartingale market and arbitrage of the first kind](semimartingale-market-and-arbitrage-of-the-first-kind.md)

## Proof

Let $Z$ be an ELMD and let $\xi \ge 0$ be such that for every $x > 0$ some $X \in \mathcal X$ with $X(0) = x$ has $X(T) \ge \xi$. Choose such $X_k \in \mathcal X$ with $X_k(0) = 1/k$. Each $ZX_k$ is a nonnegative local martingale, hence a supermartingale by Fatou's lemma applied along a localizing sequence, so

$$E[Z(T)\xi] \le E[Z(T)X_k(T)] \le Z(0)X_k(0) = 1/k$$

for every $k$, and $E[Z(T)\xi] \le 0$. As $Z(T) > 0$ and $\xi \ge 0$ almost surely, this forces $\xi = 0$ almost surely, so $\xi$ is not an arbitrage of the first kind.

## Sources

- C. Kardaras, "Market viability via absence of arbitrage of the first kind", *Finance and Stochastics* 16(4):651–667, 2012, <https://doi.org/10.1007/s00780-012-0172-5>, read from the published version linked on the author's publication page <http://stats.lse.ac.uk/kardaras/>: Section 3.1, the first paragraph of the proof of Theorem 2.1.
