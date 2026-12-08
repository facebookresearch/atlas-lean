# The generalized English auction

In the *generalized English auction* for [position auctions](gsp-and-vcg-payments-in-position-auctions.md), with $N \ge 2$ positions, $K = N + 1$ advertisers and $\alpha_{N+1} = 0$, a clock price rises continuously from $0$ and advertisers drop out at any time; the auction ends when the next-to-last advertiser drops out. The last remaining advertiser gets the top position and pays per click the price at which the next-to-last dropped out, the next-to-last gets the second position and pays the price at which the third-to-last dropped out, and so on. Values per click are drawn independently from a continuous distribution on $[0, \infty)$ with a continuous density that is positive on $(0, \infty)$, and click-through rates are common knowledge. A strategy is a drop-out price $p_k(i, h, s_k)$ for each number $i$ of remaining advertisers, history $h = (b_{i+1}, \dots, b_{N+1})$ of earlier drop-out prices and value $s_k$.

## Depends on

- [GSP and VCG payments in position auctions](gsp-and-vcg-payments-in-position-auctions.md)

## Proof depends on

None.

## Sources

- Benjamin Edelman, Michael Ostrovsky and Michael Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523, Section IV (pp. 251–252).
