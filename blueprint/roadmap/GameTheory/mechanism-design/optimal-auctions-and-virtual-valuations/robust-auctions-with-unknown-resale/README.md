# Robust auctions with unknown resale

A seller who knows the bidders' independent value distributions on $[0,1]$, with continuous strictly positive densities, but nothing about the resale market, and maximizes revenue against the worst resale procedure, can do no better than the Vickrey auction when she must sell: under the Bertrand resale procedure the expected revenue of every equilibrium that sells with probability one, in any auction, is at most the Vickrey revenue, and truthful bidding in the Vickrey auction survives every resale procedure. More generally, in every Ausubel–Cramton–Vickrey auction, which sells to the highest bidder at his threshold price under bidder-specific reserve prices, participating and reporting one's true value is an ex post equilibrium for every feasible and individually rational resale procedure, and no resale follows.

## Idea

The classic optimal auction raises revenue by sometimes misallocating to weaker bidders, cutting the stronger bidders' information rents. If values become public after the auction and losers compete to buy from the winner, a high-value bidder can bid almost nothing, still force a sale, and buy in resale at the second-highest value, so misallocation no longer reduces his rent and the seller keeps at most the Vickrey revenue. An efficient auction that charges each winner his threshold price leaves no bidder a resale gain from deviating, so truthful bidding remains an equilibrium whatever the resale market does.

## Statements

- [The Vickrey auction is robustly optimal when the seller must sell](the-vickrey-auction-is-robustly-optimal-when-the-seller-must-sell.md): the main statement.
- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md): the model.
- [Ausubel–Cramton–Vickrey auction](ausubel-cramton-vickrey-auction.md): the efficient auctions with bidder-specific reserves.
- [Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale](truthful-bidding-in-an-ausubel-cramton-vickrey-auction-survives-any-resale.md): the ex post equilibrium.
- [Expected revenue under Bertrand resale is expected virtual surplus](expected-revenue-under-bertrand-resale-is-expected-virtual-surplus.md): incentive compatibility pins down revenue through the allocation rule.
- [Recursive reserve prices and their shadow-price function](recursive-reserve-prices-and-their-shadow-price-function.md): the reserve prices of the optimal ACV auction.
- [An Ausubel–Cramton–Vickrey auction with recursive reserves is robustly optimal](an-ausubel-cramton-vickrey-auction-with-recursive-reserves-is-robustly-optimal.md): the can-keep case.
- [Without information revelation a posted price beats the Vickrey auction](without-information-revelation-a-posted-price-beats-the-vickrey-auction.md): why information revelation matters.
- [ACV auctions stay robustly optimal under uncertain value distributions](acv-auctions-stay-robustly-optimal-under-uncertain-value-distributions.md): robustness to the priors.
- [One more bidder beats any auction under worst-case resale](one-more-bidder-beats-any-auction-under-worst-case-resale.md): a Bulow–Klemperer bound.
- [Reserve prices gain exponentially little under worst-case resale](reserve-prices-gain-exponentially-little-under-worst-case-resale.md): many bidders.
- [Without resale optimal auctions gain polynomially over Vickrey](without-resale-optimal-auctions-gain-polynomially-over-vickrey.md): the contrast without resale.
- [A common zero of virtual values makes Vickrey with that reserve robustly optimal](a-common-zero-of-virtual-values-makes-vickrey-with-that-reserve-robustly-optimal.md): beyond regularity.
- [A symmetric example where the robust optimal auction is not ACV](a-symmetric-example-where-the-robust-optimal-auction-is-not-acv.md): limits of ACV optimality.
- [An informed zero-value reseller lets the seller extract the full surplus](an-informed-zero-value-reseller-lets-the-seller-extract-the-full-surplus.md): why a known resale procedure invites misallocation.
- [Vickrey with lazy reserves solves the relaxed problem but invites non-local deviations](vickrey-with-lazy-reserves-solves-the-relaxed-problem-but-invites-non-local-deviations.md): why local constraints are not enough.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 1 (the zero-bidder examples), Section 2 (Lemma 1), Section 3 (Theorem 1), Section 4.2 (formulas (9)–(12)), Section 4.3 (Definition 1 and Theorem 2), Sections 4.4–4.6 (Theorem 3 and Corollary 2), Section 5 (Propositions 1–4, the examples and footnotes 18–23) and Appendices C–F.
