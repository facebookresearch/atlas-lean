# The LOS greedy mechanism is truthful and √m-approximate

Let $m=|G|\ge1$. Each participant reports one nonempty bundle $S_i\subseteq G$ and one nonnegative real bid $b_i$. Fix a total priority order on the participants, independent of all reports. Rank them by decreasing $d_i=b_i/\sqrt{|S_i|}$, using that priority for equal scores. Starting with no used goods, accept $i$ if and only if its request is disjoint from the used goods, then add the accepted request to the used set. Write $W$ for the accepted bidders. Each winner receives exactly its request, and each loser pays zero.

To price winner $i$, rerun the allocation **without $i$**. Among the winners of that run whose requests meet $S_i$, let $M_i$ be the largest score, or zero if there are no such winners. Charge $p_i=\sqrt{|S_i|}\,M_i$. A rejected rival is not a price setter merely because its request overlaps. At bid $p_i$, the report wins precisely when $i$ precedes every removal-run blocker attaining $M_i$ in the fixed priority; with no blockers this is vacuously true.

Truthful reporting is a dominant strategy for both coordinates, and truthful utility is nonnegative. For every feasible set $T$ **of these participants**, the reported welfare satisfies
$\sum_{j\in T} b_j\le\sqrt m\sum_{i\in W}b_i$.
This compares reported values, not payments, and does not divide by a possibly zero greedy welfare.

## Proof sketch

For fixed rivals and request, the two scans agree until the candidate is considered. An earlier intersecting winner in the removal run prevents acceptance; otherwise the candidate is accepted. The price above is therefore the infimum of winning bids, including when the tie at the infimum loses. Raising the bid or shrinking the request cannot introduce an earlier blocker when the score improves. Exact awards, monotonicity and critical payments give truthfulness.

Charge each $j\in T\cap W$ to itself and each $j\in T\setminus W$ to the first accepted bidder that blocked it. In the resulting group $B_i$, each request meets $S_i$ and has score at most $d_i$. The comparator requests are pairwise disjoint, so $|B_i|\le |S_i|$ and $\sum_{j\in B_i}|S_j|\le m$. Cauchy–Schwarz bounds their total bid by $d_i\sqrt{|B_i|\sum_{j\in B_i}|S_j|}\le\sqrt m\,b_i$. The charge assigns each comparator bidder exactly once.

## Depends on

- [Single-minded bidders and combinatorial auction mechanisms](single-minded-bidders-and-combinatorial-auction-mechanisms.md)
- [Dominant-strategy incentive compatibility](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Proof depends on

- [Characterization of truthful mechanisms for single-minded bidders](characterization-of-truthful-mechanisms-for-single-minded-bidders.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied to the all-ones vector and the vector of square roots of request sizes in $B_i$.

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, §11.2, pp. 273–275: Figure 11.1 for the allocation, Lemma 11.9 for the incentive characterization, and Lemma 11.10 for the welfare bound. The figure’s printed payment test compares a candidate with every earlier request except bidder $i$’s, including rejected requests. That is not the removal-run payment above.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002: Theorem 7.2 gives the square-root welfare bound. Section 10, Definition 10.1 and Theorem 10.2 use the first rival denied because of the winner, with the average-bid-per-good score and no ties. Above, the same removal argument uses the square-root score and resolves ties by fixed priority; §9, Theorem 9.6 gives the sufficient incentive conditions.
