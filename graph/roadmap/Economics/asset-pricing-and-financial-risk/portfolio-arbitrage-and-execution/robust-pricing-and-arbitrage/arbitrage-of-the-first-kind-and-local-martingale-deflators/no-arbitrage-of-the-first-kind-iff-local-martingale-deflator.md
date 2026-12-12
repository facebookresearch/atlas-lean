# No arbitrage of the first kind is equivalent to existence of a local martingale deflator

In a [semimartingale market with nonnegative wealth processes](semimartingale-market-and-arbitrage-of-the-first-kind.md) with a one-dimensional semimartingale $S$, condition $\mathrm{NA}_1$ holds if and only if there is at least one equivalent local martingale deflator.

## Depends on

- [Semimartingale market and arbitrage of the first kind](semimartingale-market-and-arbitrage-of-the-first-kind.md)

## Proof depends on

- [Local martingale deflators exclude arbitrage of the first kind](local-martingale-deflators-exclude-arbitrage-of-the-first-kind.md)
- [A nearby equivalent measure under which a wealth process is a local martingale numéraire](change-of-measure-making-a-numeraire-a-local-martingale-deflator.md)

## Proof route

One implication is the exclusion of arbitrage of the first kind by a deflator. For the other, take $\tilde P$ and $\tilde X$ from the change-of-measure theorem and set $Z(t) = (1/\tilde X(t))\,(d\tilde P/dP)|_{\mathcal F(t)}$; equivalence gives $Z(0) = 1$ and $Z(T) > 0$, and the local $\tilde P$-martingale property of $X / \tilde X$ makes $ZX$ a local $P$-martingale for every $X \in \mathcal X$.

## Sources

- C. Kardaras, "Market viability via absence of arbitrage of the first kind", *Finance and Stochastics* 16(4):651–667, 2012, <https://doi.org/10.1007/s00780-012-0172-5>, read from the published version linked on the author's publication page <http://stats.lse.ac.uk/kardaras/>: Section 2.5, Theorem 2.1; Section 3.1, the proof of Theorem 2.1 from Theorem 3.1.
