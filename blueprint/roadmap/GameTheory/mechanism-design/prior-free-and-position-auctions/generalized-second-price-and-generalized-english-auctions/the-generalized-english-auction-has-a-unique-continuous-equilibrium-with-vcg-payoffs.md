# The generalized English auction has a unique continuous equilibrium with VCG payoffs

In the [generalized English auction](the-generalized-english-auction.md), the unique perfect Bayesian equilibrium with strategies continuous in $s_k$ has an advertiser with value $s_k$ drop out at price

$$
p_k(i, h, s_k) = s_k - \frac{\alpha_i}{\alpha_{i-1}} (s_k - b_{i+1}),
$$

where $b_{i+1}$ is the last drop-out price ($0$ if none). In this equilibrium each advertiser's position and payoff are the same as in the dominant-strategy equilibrium of VCG, and the equilibrium is ex post: each advertiser's strategy is a best response to the others' strategies whatever their realized values.

## Proof sketch

With $i$ advertisers left and last drop-out price $b_{i+1}$, the price $q(i, b_{i+1}, s)$ in the display makes a bidder with value $s$ indifferent between position $i$ at price $b_{i+1}$ and position $i - 1$ at that price. Dropping out before $q$ is dominated, and continuous equilibrium strategies may be taken increasing in the value. If some type stayed beyond $q$, the lowest such type would, after the next drop-out, prefer to drop slightly earlier: it gains a position-$i$ payoff above what waiting yields, a contradiction worked out separately when other types drop out at that price with positive or zero probability. So every type drops out exactly at $q$, which reproduces the VCG positions and prices.

## Depends on

- [The generalized English auction](the-generalized-english-auction.md)
- [GSP and VCG payments in position auctions](gsp-and-vcg-payments-in-position-auctions.md)

## Proof depends on

- [The VCG-equivalent equilibrium is the worst locally envy-free equilibrium for the seller](the-vcg-equivalent-equilibrium-is-the-worst-locally-envy-free-equilibrium-for-the-seller.md)

## Sources

- Benjamin Edelman, Michael Ostrovsky and Michael Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523, Section IV, Theorem 2, and the Appendix, proof of Theorem 2 (pp. 252, 256–258).
