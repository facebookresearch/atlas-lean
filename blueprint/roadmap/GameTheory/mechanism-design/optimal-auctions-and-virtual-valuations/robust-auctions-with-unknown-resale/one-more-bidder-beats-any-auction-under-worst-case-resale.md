# One more bidder beats any auction under worst-case resale

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), suppose every bidder's distribution is regular, that is, its [virtual valuation](../virtual-value.md) is increasing. Under the Bertrand resale procedure, the expected revenue of every auction, in every equilibrium, is at most the expected revenue of the Vickrey auction with no reserve under truthful bidding on the bidders $1, \dots, n$ together with one added bidder $n+1$, whose value is independent of the others and has a distribution that first-order stochastically dominates those of all other bidders. This extends Bulow and Klemperer (1996) to asymmetric bidders when resale is possible.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

None.

## Expansion

The source proves it in its Online Appendix. Footnote 21 says the proof compares the Vickrey auction with the relaxed problem of maximizing expected virtual surplus under Bertrand resale, which uses only regularity. A good expansion bounds every auction's revenue by the relaxed optimum, using the revenue formula under Bertrand resale, and shows that the Vickrey auction with the added dominant bidder earns at least that optimum. Footnote 22's contrast without resale, Example 4.6 of Hartline and Roughgarden (2009), is cited and not part of this task.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.2, Proposition 2 and footnotes 21–22 (p. 19).
