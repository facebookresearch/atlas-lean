# Unbalanced random matching markets

In a random two-sided market with $n$ men and $n+k$ women, a single extra woman already makes the short side choosy: with high probability men get wives of average rank at most about $\log n$, women get husbands of average rank at least about $n/\log n$, and the core is small.

**Setting.** There are $n$ men and $n+k$ women with $1\leq k=k(n)\leq n$. Each agent's preference is a complete strict ranking of all agents on the other side, all rankings drawn independently and uniformly at random. Ranks are counted from $1$ for the most preferred partner. In any stable matching all $n$ men are matched and the same set of $n$ women is matched.

**Theorem (Ashlagi, Kanoria and Leshno 2017).** For every $\varepsilon>0$, with probability tending to $1$ as $n\to\infty$, the following hold simultaneously in every stable matching:

- the men's average rank of their wives is at most $(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k}$;
- the matched women's average rank of their husbands is at least

$$ \frac{n}{1+(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k}}; $$

- the fraction of agents who have more than one stable partner is at most $\varepsilon$.

## Expansion

- Analyze men-proposing and women-proposing deferred acceptance through the principle of deferred decisions, tracking the number of proposals as a coupon-collector process with $k$ extra women.
- Show that the women-optimal stable matching already gives men an average rank of order $\frac{n+k}{n}\log\frac{n+k}{k}$, which bounds every stable matching.
- Translate total proposal counts into women's ranks and show that men-optimal and women-optimal matchings agree for all but a vanishing fraction of agents.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Ashlagi, Y. Kanoria and J. D. Leshno, Unbalanced Random Matching Markets: The Stark Effect of Competition, Journal of Political Economy 125(1) (2017) 69-98: [doi:10.1086/689869](https://doi.org/10.1086/689869).
- Related record (conference abstract): Unbalanced random matching markets, Proceedings of the Fourteenth ACM Conference on Electronic Commerce (2013) 27-28: [doi:10.1145/2482540.2482590](https://doi.org/10.1145/2482540.2482590).
