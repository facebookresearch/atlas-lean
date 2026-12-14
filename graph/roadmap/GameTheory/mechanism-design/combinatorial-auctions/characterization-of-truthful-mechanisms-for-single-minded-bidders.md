# Characterization of truthful mechanisms for single-minded bidders

Let $I$ be a set with decidable equality of [single-minded bidders](single-minded-bidders-and-combinatorial-auction-mechanisms.md) and $G$ a set of goods. A report, or a type, of a bidder is a pair $(S,b)$ of a nonempty finite set $S\subseteq G$, its request, and a real bid $b\ge0$. A deterministic mechanism assigns to each profile $r$ of reports, one for each bidder, a finite set $W(r)\subseteq I$ of winners and a real payment $p_i(r)$ of each bidder $i$. Each winner receives exactly the goods it requests and each loser nothing; the winners' requests need not be disjoint. A bidder of type $(T,v)$ that receives a set $A$ of goods and pays $p$ has utility $v-p$ if $T\subseteq A$ and $-p$ otherwise. Assume that losers pay $0$, that all payments are nonnegative, and that for every profile $r$ each bidder has nonnegative utility when its type is its report $r_i$ (ex-post individual rationality at truthful reports).

The mechanism is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md), that is, no bidder can increase its utility, whatever the others report, by reporting anything other than its type, **if and only if** the following hold for each bidder $i$ and each fixed profile of the other reports:

1. If $i$ wins with $(S,b)$, then it wins with $(S',b')$ for every nonempty $S'\subseteq S$ and every $b'>b$.
2. If $i$ wins with $(S,b)$, it pays $c(S)=\inf D(S)$, where $D(S)$ is the set of the bids $b'\ge0$ with which $i$ wins with the request $S$.

## Remarks

The source's claims beyond the statement above. Blumrosen and Nisan, Lemma 11.9 (Lemma 1.9 in the authors' copy of the chapter, quoted here): "A mechanism for single-minded bidders in which losers pay $0$ is incentive compatible if and only if it satisfies the following two conditions: (i) Monotonicity: A bidder who wins with bid $(S^*_i, v^*_i)$ keeps winning for any $v'_i > v^*_i$ and for any $S'_i \subset S^*_i$ (for any fixed settings of the other bids). (ii) Critical Payment: A bidder who wins pays the minimum value needed for winning: the infimum of all values $v'_i$ such that $(S^*_i, v'_i)$ still wins."

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Lemma 11.9, pp. 274–275 (the characterization; the text proves sufficiency); in the authors' copy of the chapter, <https://www.cs.huji.ac.il/w~noam/bn-ca.pdf>, it is Lemma 1.9, with Definition 1.7.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §9, Lemmas 9.1–9.5 and Theorem 9.6 (sufficiency under the stronger condition that shrinking the request preserves a win even at the same bid, $b'=b$), and the remark there that critical payments are necessary; Lemmas 1–5 and Theorem 4 of Section 9 in arXiv:cs/0202017v1.
- The sources prove sufficiency for their versions of the conditions. The necessary direction under the assumptions above is derived here.
