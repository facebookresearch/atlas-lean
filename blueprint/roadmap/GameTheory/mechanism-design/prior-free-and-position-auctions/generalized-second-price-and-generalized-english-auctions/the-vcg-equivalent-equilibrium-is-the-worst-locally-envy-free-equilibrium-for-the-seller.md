# The VCG-equivalent equilibrium is the worst locally envy-free equilibrium for the seller

In the complete-information game induced by [GSP](gsp-and-vcg-payments-in-position-auctions.md), label advertisers so that $s_1 > s_2 > \dots$, and let the strategy profile $B^*$ have advertiser $j \in \{2, \dots, \min\{N + 1, K\}\}$ bid $b_j^* = p^{V,(j-1)} / \alpha_{j-1}$, the VCG payment per click of advertiser $j - 1$ when all bid truthfully, and advertiser $1$ bid $b_1^* = s_1$. Then $B^*$ is a locally envy-free equilibrium in which every advertiser's position and payment equal those of the dominant-strategy equilibrium of VCG, and in every locally envy-free equilibrium the seller's total revenue is at least its revenue under $B^*$.

## Proof sketch

The bids are strictly decreasing because $\alpha_j s_j > p^{V,(j)}$, so positions match VCG and, by construction, so do payments; underbidding reproduces a VCG deviation, overbidding into position $j' < j$ costs at least the gain because values are decreasing, and each bidder is indifferent to swapping with the one above, so $B^*$ is locally envy-free. Locally envy-free equilibria correspond to stable assignments of the assignment game between positions and advertisers, and the advertiser-optimal stable assignment has VCG payments; in any stable assignment payments are at least these, by induction from the last position.

## Depends on

- [GSP and VCG payments in position auctions](gsp-and-vcg-payments-in-position-auctions.md)
- [Existence of a locally envy-free equilibrium of the generalized second-price auction](../existence-of-a-locally-envy-free-equilibrium-of-the-generalized-second-price-auc.md)

## Proof depends on

- [GSP payments are at least VCG payments for the same bids](gsp-payments-are-at-least-vcg-payments-for-the-same-bids.md)

## Sources

- Benjamin Edelman, Michael Ostrovsky and Michael Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523, Section III, Theorem 1, and the Appendix, Lemmas 1–2 and the proof of Theorem 1 (pp. 250–251, 254–256).
