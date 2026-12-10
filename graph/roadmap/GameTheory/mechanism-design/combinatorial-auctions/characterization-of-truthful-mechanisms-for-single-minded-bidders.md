# Characterization of truthful mechanisms for single-minded bidders

Consider a deterministic exact-allocation mechanism for nonempty requests and nonnegative real bids. Assume nonnegative payments, zero payment on a loss, and ex-post individual rationality at truthful reports. The mechanism is dominant-strategy incentive compatible for joint reports of bundle and bid **if and only if** the following hold for each bidder and each fixed profile of the other reports:

1. If $(S,b)$ wins, then $(S',b')$ wins for every nonempty $S'\subseteq S$ and $b'>b$.
2. Every winning report $(S,b)$ pays $c(S)=\inf D(S)$, where $D(S)$ is the set of winning nonnegative bids on this same request. There is no winning-payment requirement for a request that never wins.

At a finite cutoff the outcome at equality may be either win or loss. The statement is about truthful **utility**, not a unique best report.

## Remarks

**The source's claims beyond the statement above.**

Blumrosen and Nisan, Lemma 11.9 (Lemma 1.9 in the authors' copy of the chapter, quoted here): "A mechanism for single-minded bidders in which losers pay $0$ is incentive compatible if and only if it satisfies the following two conditions: (i) Monotonicity: A bidder who wins with bid $(S^*_i, v^*_i)$ keeps winning for any $v'_i > v^*_i$ and for any $S'_i \subset S^*_i$ (for any fixed settings of the other bids). (ii) Critical Payment: A bidder who wins pays the minimum value needed for winning: the infimum of all values $v'_i$ such that $(S^*_i, v'_i)$ still wins."

## Depends on

- [Single-minded bidders and combinatorial auction mechanisms](single-minded-bidders-and-combinatorial-auction-mechanisms.md)
- [Dominant-strategy incentive compatibility](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Expansion

*(Necessity: derived, not stated in the source. Sufficiency: the source's proof of Lemma 1.9, adapted here to strict-value monotonicity and the infimum payment.)*

**Necessity.** For fixed $S$, two winning reports must pay the same amount: either winning type could submit the other's bid and receive the same award. Call the amount $p$. Individual rationality gives $p\le b$ for every winning bid $b$. A losing type $z$ cannot gain by obtaining $S$ at price $p$, so $z\le p$. On the full nonnegative real domain these inequalities force $p=\inf D(S)$ when $D(S)$ is nonempty. If $(S,b)$ wins but $(S',b')$ loses with $S'\subseteq S$ and $b'>b$, the latter true type can obtain an award containing $S'$ for at most $b$, a strict gain.

**Sufficiency.** A truthful loser gets zero; a truthful winner pays at most its value. A deviation that loses or fails to cover the true request $T$ cannot improve this utility. If the deviation wins a superset $S\supseteq T$, strict-value monotonicity gives $c(T)\le c(S)$: every bid strictly above any winning bid on $S$ wins on $T$. A truthful winner then pays no more than the deviator. A truthful loser has value at most $c(T)$ and cannot profit by buying at $c(S)$. Neither comparison requires the endpoint to win.

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Lemma 11.9, pp. 274–275 (the characterization; the text proves sufficiency); read in the authors' copy of the chapter, <https://www.cs.huji.ac.il/w~noam/bn-ca.pdf>, where it is Lemma 1.9.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §9, Lemmas 9.1–9.5 and Theorem 9.6 (sufficiency under the stronger condition that shrinking the request preserves a win even at the same bid, $b'=b$).
