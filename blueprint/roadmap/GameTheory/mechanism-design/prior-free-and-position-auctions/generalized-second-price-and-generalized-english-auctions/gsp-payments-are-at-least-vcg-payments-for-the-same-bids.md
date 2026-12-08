# GSP payments are at least VCG payments for the same bids

If all advertisers submit the same bids under the two mechanisms of [the position auction](gsp-and-vcg-payments-in-position-auctions.md), each advertiser's payment under GSP is at least its payment under VCG.

## Proof sketch

By induction from the last allocated position: there the payments agree, and for $i < \min\{N, K\}$,

$$
p^{(i)} - p^{V,(i)} \ge \alpha_i b^{(i+1)} - (\alpha_i - \alpha_{i+1}) b^{(i+1)} - \alpha_{i+1} b^{(i+2)} = \alpha_{i+1} \big( b^{(i+1)} - b^{(i+2)} \big) \ge 0,
$$

using the induction hypothesis $p^{V,(i+1)} \le \alpha_{i+1} b^{(i+2)}$.

## Depends on

- [GSP and VCG payments in position auctions](gsp-and-vcg-payments-in-position-auctions.md)

## Proof depends on

None.

## Sources

- Benjamin Edelman, Michael Ostrovsky and Michael Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523, Section II, Remark 1 (pp. 248–249).
