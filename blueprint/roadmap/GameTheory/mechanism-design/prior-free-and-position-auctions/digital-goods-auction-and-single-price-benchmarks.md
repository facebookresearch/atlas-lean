# Digital goods auction and single-price benchmarks

A seller has an unlimited supply of identical copies at zero cost. Each of finitely many bidders wants at most one copy and reports a nonnegative real bid. At price $p\ge0$ every bidder with $b_i\ge p$ buys, including at equality. Profit is total payment, not the sum of the buyers’ values.

Sort the $n$ bids as $b_{(1)}\ge\cdots\ge b_{(n)}$, counting each bidder once, even when bids tie. With the option not to sell, define

$$\mathcal F(b)=\max\bigl(\{0\}\cup\{k b_{(k)}:1\le k\le n\}\bigr),\qquad
\mathcal F^{(2)}(b)=\max\bigl(\{0\}\cup\{k b_{(k)}:2\le k\le n\}\bigr).$$

The second benchmark restricts positive-revenue sales to prices with at least two buyers. Although a price $b_{(k)}$ can serve **more** than $k$ bidders on ties, taking the last rank at that price counts all of them. An empty profile has both benchmarks zero; a one-bidder profile has $\mathcal F^{(2)}=0$ even when its unrestricted benchmark is positive.

For $\beta>0$, a randomized auction is **$\beta$-competitive** against $\mathcal F^{(2)}$ if for every fixed bid profile $b$, its expected profit over the auction’s randomness is at least $\mathcal F^{(2)}(b)/\beta$. There is no prior distribution on the bids in this comparison.

## Depends on

- [Single-parameter quasilinear mechanisms: model, DSIC and IR](../myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md)

## Sources

- J. D. Hartline and A. R. Karlin, “Profit Maximization in Mechanism Design”, in [*Algorithmic Game Theory*](https://www.cambridge.org/core/books/algorithmic-game-theory/0092C07CA8B724E1B1BE2238DDD66B38), Cambridge University Press, 2007, §§13.4.1–13.4.2, Definitions 13.32–13.34, and §13.4.4, Definition 13.39.
