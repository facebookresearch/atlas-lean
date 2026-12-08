# GSP and VCG payments in position auctions

In the [position auction](../position-auction-and-locally-envy-free-assignment.md), $N$ positions have click-through rates $\alpha_1 > \alpha_2 > \dots > \alpha_N$ and $K$ advertisers have values per click $s_k$; advertiser $k$ in position $i$ earns $\alpha_i s_k$ minus its payment. With bids $b_k \ge 0$, let $b^{(j)}$ be the $j$-th highest bid and $g(j)$ its bidder; both mechanisms give position $i$ to $g(i)$ for $i \le \min\{N, K\}$. Under the *generalized second-price* (GSP) auction, $g(i)$ pays $p^{(i)} = \alpha_i b^{(i+1)}$, with $b^{(K+1)} = 0$. Under VCG, the last allocated position pays the same as under GSP, and for $i < \min\{N, K\}$

$$
p^{V,(i)} = (\alpha_i - \alpha_{i+1})\, b^{(i+1)} + p^{V,(i+1)}.
$$

A pure Nash equilibrium of the simultaneous-move, complete-information game induced by GSP is *locally envy-free* if no advertiser can improve its payoff by exchanging bids with the advertiser ranked one position above it: $\alpha_i s_{g(i)} - p^{(i)} \ge \alpha_{i-1} s_{g(i)} - p^{(i-1)}$ for all $i \le \min\{N + 1, K\}$.

## Depends on

- [Position auction and locally envy-free assignment](../position-auction-and-locally-envy-free-assignment.md)

## Proof depends on

None.

## Sources

- Benjamin Edelman, Michael Ostrovsky and Michael Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523, Sections II–III, Definition 1 (pp. 247–250).
