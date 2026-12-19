# Characterization of truthful mechanisms for single-minded bidders

Consider a deterministic exact-allocation mechanism for nonempty requests and nonnegative real bids. Assume nonnegative payments, zero payment on a loss, and ex-post individual rationality at truthful reports. The mechanism is dominant-strategy incentive compatible for joint reports of bundle and bid **if and only if** the following hold for each bidder and each fixed profile of the other reports:

1. If $(S,b)$ wins, then $(S',b')$ wins for every nonempty $S'\subseteq S$ and $b'>b$.
2. Every winning report $(S,b)$ pays $c(S)=\inf D(S)$, where $D(S)$ is the set of winning nonnegative bids on this same request. There is no winning-payment requirement for a request that never wins.

At a finite cutoff the outcome at equality may be either win or loss. The statement is about truthful **utility**, not a unique best report.

## Remarks

**The source's claims beyond the statement above.**

Blumrosen and Nisan, Lemma 11.9 (Lemma 1.9 in the authors' copy of the chapter, read here): for single-minded bidders, a mechanism under which losing bidders pay $0$ is incentive compatible exactly when it meets two conditions, (i) Monotonicity: a bidder winning with bid $(S^*_i, v^*_i)$ still wins with any $v'_i > v^*_i$ and any $S'_i \subset S^*_i$, the other bids being held fixed; (ii) Critical Payment: a winning bidder pays the least value with which it would still win, the infimum of the $v'_i$ for which $(S^*_i, v'_i)$ wins.

## Depends on

- [Single-minded bidders and combinatorial auction mechanisms](single-minded-bidders-and-combinatorial-auction-mechanisms.md)
- [Dominant-strategy incentive compatibility](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Lemma 11.9, pp. 274–275 (the characterization; the text proves sufficiency); read in the authors' copy of the chapter, <https://www.cs.huji.ac.il/w~noam/bn-ca.pdf>, where it is Lemma 1.9.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §9, Lemmas 9.1–9.5 and Theorem 9.6 (sufficiency under the stronger condition that shrinking the request preserves a win even at the same bid, $b'=b$).
