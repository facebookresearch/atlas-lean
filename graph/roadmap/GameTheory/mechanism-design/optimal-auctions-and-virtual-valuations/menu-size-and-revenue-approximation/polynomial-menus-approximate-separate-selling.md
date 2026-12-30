# Polynomial menus approximate the revenue of selling separately

For every $0 < \varepsilon < 1$ there is $d = d(\varepsilon)$ such that, for every number of items $n \ge 1$ and all probability distributions $F_1, \dots, F_n$ on $\mathbb{R}_+$,

$$\mathrm{Rev}_{n^{d}}(F_1 \times \dots \times F_n) \ge (1 - \varepsilon) \cdot \mathrm{SRev}(F_1 \times \dots \times F_n), \qquad \mathrm{SRev}(F_1 \times \dots \times F_n) = \sum_{i=1}^n \sup_{t \ge 0} t \cdot \Pr_{v_i \sim F_i}[v_i \ge t],$$

with $(1 - \varepsilon) \cdot \infty = \infty$. Here $\mathrm{Rev}_{n^d}$ is the supremum of the expected revenue from one additive buyer over finite menus with at most $n^d$ entries other than the null entry. $\mathrm{SRev}$ is the revenue of selling each item separately at posted prices; the suprema need not be attained. By the one-item characterization in the paper's Appendix A (p. 304), each term is the optimal revenue from that item alone in the supremum. This is the one-item benchmark used in §3, Definition 3.1 and the proof of Theorem 1.3. The exponent $d$ depends only on $\varepsilon$, while selling the items separately is itself a menu with up to $2^n - 1$ entries. The benchmark is $\mathrm{SRev}$, not the optimal revenue $\mathrm{Rev}(F_1 \times \dots \times F_n)$; whether polynomial menus approximate the optimal revenue for every fixed $\varepsilon$ is the question the source poses as its Open Problem 1.6.

## Proof sketch

Use the source's construction with near-optimal posted prices. Let $\tilde\varepsilon = \varepsilon/6$ and $r_i = \sup_t t \Pr[v_i \ge t]$. If some $r_i = \infty$, posted prices for item $i$ alone, each a menu with one entry, have unbounded revenues, so the left side is $\infty$. If all $r_i = 0$ there is nothing to show. If $n < 1/\tilde\varepsilon$, selling separately has at most $2^n - 1 \le n^{d}$ entries once $d \ge 1/\tilde\varepsilon$. Items with $r_i=0$ may be omitted from the sale. Otherwise scale prices so that $\max_i r_i = 1$; then $1 \le \mathrm{SRev} \le n$. For each item pick a price $c_i$ with $c_i p_i \ge (1 - \tilde\varepsilon) r_i$, where $p_i = \Pr[v_i \ge c_i]$; the source takes $c_i p_i = r_i$, which need not be possible, since the supremum need not be attained (for $\Pr[v \ge t] = 1/(1+t)$ every price earns $t/(1+t) < 1$). Sort the items:

- Low items, $c_i < \tilde\varepsilon/n$, are omitted from the sale; their total separate revenue is at most $\tilde\varepsilon/(1 - \tilde\varepsilon) \le 2\tilde\varepsilon$.
- High items, $c_i \ge n/\tilde\varepsilon$, have $p_i \le \tilde\varepsilon/n$. The buyer may buy at most one of them, at its price $c_i$; this is a menu with at most $n$ entries, and its revenue is at least $(1 - \tilde\varepsilon) \sum c_i p_i$ over these items.
- The other items fall into $2m$ buckets $B_b$, $(1+\tilde\varepsilon)^b \le c_i < (1+\tilde\varepsilon)^{b+1}$ for $-m \le b < m$, with $m = \lceil \log_{1+\tilde\varepsilon}(n/\tilde\varepsilon) \rceil$. Let $\mu_b = \sum_{i \in B_b} p_i$, the expected number $X_b$ of items of $B_b$ that the buyer values at least at their price. If $\mu_b > \tilde\varepsilon^{-3}$, offer $B_b$ as one bundle at the price $(1 - \tilde\varepsilon) \mu_b (1+\tilde\varepsilon)^b$. The indicators are independent, so $\operatorname{Var}(X_b) \le \mu_b$, and by Chebyshev's inequality the bundle sells with probability at least $1 - \tilde\varepsilon$. Otherwise split $B_b$ into groups $G$ with $\sum_{k \in G \setminus \{i\}} p_k \le \tilde\varepsilon$ for every $i \in G$, and offer each group as a bundle at the price $(1+\tilde\varepsilon)^b$; it sells whenever exactly one of its items is valued at least at its price.

The split is greedy: order the items of $B_b$ by decreasing $p_i$, close a group just after its sum first exceeds $\tilde\varepsilon$, and start the next. Leaving out the smallest member of a group leaves a sum of at most $\tilde\varepsilon$, and every group but the last has sum greater than $\tilde\varepsilon$, so there are at most $\lceil \mu_b/\tilde\varepsilon \rceil \le \tilde\varepsilon^{-4} + 1$ groups. This is the ceiling in Lemma 3.1 of the published paper, applied to the positive weights scaled by the group threshold.

The menus for the low items, the high items and each bundle act on disjoint items, so together they form one menu whose revenue is the sum of theirs. There are $O(\tilde\varepsilon^{-5} \log n)$ bundles, using $\log(n/\tilde\varepsilon) \le 2 \log n$, so the combined menu has at most $(n + 1) \cdot 2^{O(\tilde\varepsilon^{-5} \log n)} \le n^{d}$ entries for some $d$ of order $\varepsilon^{-5}$. Its revenue is at least $(1 - \tilde\varepsilon)^4 (\mathrm{SRev} - 2\tilde\varepsilon) \ge (1 - 6\tilde\varepsilon)\, \mathrm{SRev}$.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

- [Selling disjoint groups of items with separate menus](selling-disjoint-groups-with-separate-menus.md)
- [Partitioning positive weights for item pricing](partitioning-positive-weights-for-item-pricing.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Theorem 1.3 and §3 (Definition 3.1, Remark 3.1, the proof of Theorem 1.3 and Lemma 3.1); also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
- Roger B. Myerson, "Optimal Auction Design", Mathematics of Operations Research 6(1) (1981), 58–73, original one-item characterization. For the use here, see Babaioff, Gonczarowski and Nisan, Appendix A, p. 304 (the random posted-price representation), and §3, proof of Theorem 1.3.
