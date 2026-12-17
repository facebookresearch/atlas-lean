# Ashlagi–Kanoria–Leshno: competition in unbalanced random matching markets

In random marriage markets with n men, n + k women and uniformly random complete preferences, with high probability almost every agent has a single stable partner, men's average rank of wives is at most about ((n+k)/n)log((n+k)/k) in every stable matching, and women do little better than under random assignment.

**Theorem (Ashlagi, Kanoria and Leshno, 2017).** A random matching market has men $M=\{1,\dots,n\}$ and women $W=\{1,\dots,n+k\}$ with $k=k(n)\ge1$; every agent's preference list is a uniformly random strict order of all agents of the other side, independently, and every agent prefers any partner to being unmatched. A matching $\mu$ is stable if no man and woman prefer each other to their partners under $\mu$ (being unmatched counting as a partner). With $\mathrm{Rank}_m(w)$ the position of $w$ in $m$'s list (best is $1$), the men's average rank of wives is $R_{\mathrm{MEN}}(\mu)=\frac{1}{|M\setminus\bar M|}\sum_{m\in M\setminus\bar M}\mathrm{Rank}_m(\mu(m))$, where $\bar M$ is the set of men unmatched under $\mu$; the women's average rank of husbands $R_{\mathrm{WOMEN}}(\mu)$ is defined in the same way over matched women, so unmatched agents are omitted. Let MOSM and WOSM denote the men-optimal and women-optimal stable matchings. Fix $\varepsilon>0$. With probability tending to $1$ as $n\to\infty$:

1. the fraction of men and the fraction of women who have more than one stable partner are each at most $\varepsilon$; $R_{\mathrm{MEN}}(\mathrm{WOSM})\le(1+\varepsilon)R_{\mathrm{MEN}}(\mathrm{MOSM})$, and the women's average rank of husbands is likewise almost the same under all stable matchings;
2. every stable matching $\mu$ satisfies the two bounds displayed below.

$$
R_{\mathrm{MEN}}(\mu)\le(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k},\qquad R_{\mathrm{WOMEN}}(\mu)\ge\frac{n}{1+(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k}}.
$$

For $k=1$ the bounds read $R_{\mathrm{MEN}}(\mu)\le(1+\varepsilon)\log n$ and $R_{\mathrm{WOMEN}}(\mu)\ge n/((1+\varepsilon)\log n)$ in every stable matching (the factor $(n+1)/n$ and the shift from $\log(n+1)$ to $\log n$ are absorbed into $\varepsilon$ for large $n$). For $k=\lambda n$ with a constant $\lambda>0$, let $\kappa=(1+\varepsilon)(1+\lambda)\log(1+1/\lambda)$; then men's average rank is at most $\kappa$ and women's is at least $n/(1+\kappa)$ in every stable matching.

## Expansion

Both extreme stable matchings are computed by a single run of men's proposals: men-proposing deferred acceptance yields the MOSM, and an algorithm based on rejection chains moves from the MOSM to the WOSM. In each phase a woman $\hat w$ divorces her husband $m$, who resumes proposing and possibly displaces other men. The phase is an improvement phase if it ends with $\hat w$ accepting a man she prefers to $m$, giving a stable matching better for her. It is a terminal phase if it ends with a proposal to an unmatched woman; then $m$ is $\hat w$'s most preferred stable partner, and the phase is rolled back. The set $S$ of women whose best stable husband is known starts as the unmatched women, who by the rural hospitals theorem are unmatched in every stable matching. With extra women, each man in a chain proposes to an unmatched woman with substantial probability, so chains are short and mostly terminal. Analysing the random proposals by the principle of deferred decisions bounds the number of proposals, hence men's ranks, and shows that few women gain in the WOSM; women's ranks follow from the number of proposals each receives. For $k=1$, links between different chains through the set $S$ are needed.

Key unstated prerequisites needed before this node is ready for formalization:

- men-proposing deferred acceptance and the men-optimal and women-optimal stable matchings with singles
- the rural hospitals theorem for the marriage model
- the rejection-chain algorithm from the men-optimal to the women-optimal stable matching
- concentration bounds for coupon-collector-type proposal processes under the principle of deferred decisions

## Depends on

- [Stable matching with singles](../rural-hospitals-theorem/is-stable-single.md)
- [The proposal matching is the men-optimal stable matching](../proposer-optimal-stable-matching/is-man-optimal-stable-single-proposal-ma.md)
- [Women-optimality of the women-proposing matching](../proposer-optimal-stable-matching/proposal-matching-swap-woman-optimal.md)

## Proof depends on

- [Stable matching with singles](../rural-hospitals-theorem/is-stable-single.md)
- [The proposal matching is the men-optimal stable matching](../proposer-optimal-stable-matching/is-man-optimal-stable-single-proposal-ma.md)
- [Women-optimality of the women-proposing matching](../proposer-optimal-stable-matching/proposal-matching-swap-woman-optimal.md)
- [Rural hospitals theorem, marriage case: every stable matching matches the same women](../rural-hospitals-theorem/rural-hospitals-same-women.md)

## Sources

- Itai Ashlagi, Yash Kanoria and Jacob D. Leshno, "Unbalanced random matching markets: the stark effect of competition", Journal of Political Economy 125(1), 2017, pp. 69–98, [https://doi.org/10.1086/689869](https://doi.org/10.1086/689869) (Section II with Definition 1, Theorems 1 and 2 and Corollaries 1 and 2; Section III for the proof sketch).
