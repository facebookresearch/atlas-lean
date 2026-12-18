# Critical bid of a binary monotone allocation rule

Fix a bidder $i$ and the other bidders’ nonnegative reports $b_{-i}$. The bidder reports a real number $z\ge0$ and receives binary service $x_i(z,b_{-i})\in\{0,1\}$. Its **winning set** is $D_i(b_{-i})=\{z\ge0:x_i(z,b_{-i})=1\}$. Own-bid monotonicity means this set is upward closed in $[0,\infty)$.

If $D_i(b_{-i})$ is nonempty, its **critical bid** is $c_i(b_{-i})=\inf D_i(b_{-i})$. Bids below $c_i$ lose; bids strictly above it win. The endpoint can win or lose. For instance, both $[10,\infty)$ and $(10,\infty)$ have critical bid $10$, but only the first has a least winning bid.

The **critical payment** is $c_i(b_{-i})$ on a win and zero on a loss. An empty winning set means the bidder always loses and pays zero: no finite offer or choice of a real infimum of the empty set is needed. If every bid wins, the critical bid and every payment are zero.

## Depends on

- [Single-parameter quasilinear mechanisms: model, DSIC and IR](../myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md)

## Sources

- T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, [Lecture 4](https://timroughgarden.org/f13/l/l4.pdf), §1.3, “Critical Bids”.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §9, Lemma 9.1 (fixed-request winning intervals, including empty and endpoint cases).
