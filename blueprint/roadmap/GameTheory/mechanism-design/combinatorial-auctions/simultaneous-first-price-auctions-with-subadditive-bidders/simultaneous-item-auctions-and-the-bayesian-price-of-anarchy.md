# Simultaneous item auctions and the Bayesian price of anarchy

There are $m$ items and $n$ bidders with monotone valuations $v_i : 2^{[m]} \to \mathbb R_{\ge 0}$ ($v_i(S) \le v_i(T)$ whenever $S \subseteq T$) drawn independently from distributions $F_i$; $v$ is *subadditive* if $v(S_1) + v(S_2) \ge v(S_1 \cup S_2)$ for all $S_1, S_2$. In a *simultaneous first-price auction* each bidder submits a bid $b_i(j) \ge 0$ on every item, each item goes to a highest bidder, who pays its own bid, and bidder $i$'s utility is $v_i(W_i(b)) - \sum_{j \in W_i(b)} b_i(j)$ for the set $W_i(b)$ it wins. A profile of mixed strategies $s = (s_1(v_1), \dots, s_n(v_n))$ is a *Bayes–Nash equilibrium* if no bidder of any type gains in expectation by deviating to another, possibly randomized, bid, and the *Bayesian price of anarchy* is the largest ratio, over distributions and equilibria, of the expected optimal welfare $\mathbb E_v \sum_i v_i(\mathrm{OPT}_i^v)$ to the expected equilibrium welfare $\mathbb E_{v, b \sim s(v)} \sum_i v_i(W_i(b))$. For a bid vector $b$ and price vector $p$, $v(b, p)$ denotes $v$ of the set of items with $b(j) \ge p(j)$, and additive functions are identified with vectors.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous Auctions are (almost) Efficient", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 201–210, doi:10.1145/2488608.2488634, Section 2, Definitions 1–3 (pp. 203–204).
