# The Vickrey auction is robustly optimal when the seller must sell

In the model of auctions with unknown resale, under the Bertrand resale procedure the expected revenue of every equilibrium that sells with probability one, in any auction, is at most the expected revenue of the Vickrey auction with no reserve price under truthful bidding. Consequently the Vickrey auction solves the must-sell robust revenue problem $\max_\Gamma \inf_v \mathrm{Rev}(\Gamma, v)$.

## Proof sketch

Under Bertrand resale any bidder can make an arbitrarily small bid, which still forces a sale, and buy from the winner when he has the highest value; individual rationality of that low type then guarantees him nearly $\mathbb{E}[\max\{\theta_i - \theta_{(2)}, 0\}]$, his Vickrey payoff, so the seller keeps at most the Vickrey revenue. Truthful bidding in the Vickrey auction is an ex post equilibrium under every resale procedure, so its revenue is at least the Vickrey revenue against every resale procedure, and an auction and a resale procedure that bound each other's revenue in this way solve the robust problem (the source's Lemma 1).

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

- [Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale](truthful-bidding-in-an-ausubel-cramton-vickrey-auction-survives-any-resale.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 2 (Lemma 1) and Section 3 (Theorem 1 and Corollary 1).
