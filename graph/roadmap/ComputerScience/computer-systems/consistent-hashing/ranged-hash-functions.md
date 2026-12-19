# Ranged hash functions

Let $\mathcal I$ be a set of items and $\mathcal B$ a set of buckets; neither needs to be finite or enumerable. A *view* is a nonempty subset $\mathcal V \subseteq \mathcal B$ of the buckets. A *ranged hash function* $f$ assigns to every view $\mathcal V$ and item $i$ a bucket $f_{\mathcal V}(i)$ of that view. The following hold.

1. **Values lie in their views.** $f_{\mathcal V}(i) \in \mathcal V$ for every view $\mathcal V$ and item $i$.
2. **Representation.** Conversely, every assignment $g$ of a bucket $g_{\mathcal V}(i) \in \mathcal V$ to each view $\mathcal V$ and item $i$ is given by a ranged hash function: there is $h$ with $h_{\mathcal V}(i) = g_{\mathcal V}(i)$ for all $\mathcal V$ and $i$.
3. **Families.** A *ranged hash family* is a map $s \mapsto f^s$ from an index set $S$ to ranged hash functions. For a discrete probability law $\mu$ on $S$, drawing an index with law $\mu$ gives the law of a random ranged hash function, which assigns to each ranged hash function $g$ the probability $\sum_{s \in S,\ f^s = g} \mu(s)$. Evaluations in different views or at different items thus use the same draw; no uniformity or independence is assumed.
4. **Monotonicity.** $f$ is *monotone* exactly when, for all views $\mathcal V \subseteq \mathcal W$ and items $i$, $f_{\mathcal W}(i) \in \mathcal V$ implies $f_{\mathcal V}(i) = f_{\mathcal W}(i)$: when the view grows, an item moves only to a newly added bucket.
5. **$\pi$-hash functions.** For any natural number $n$ and any family of bijections $\mathrm{rank}_i$ from $\mathcal B$ onto the ranks $j$ with $0 \le j < n$, one for each item $i$ (rank $0$ first; the ranks are the positions in a permutation $\pi(i)$ of the buckets), the $\pi$-hash function chooses in each view the available bucket of least rank. A ranged hash function $f$ equals this $\pi$-hash function exactly when, for all views $\mathcal V$, items $i$ and buckets $b$, $f_{\mathcal V}(i) = b$ holds if and only if $b \in \mathcal V$ and $\mathrm{rank}_i(b) \le \mathrm{rank}_i(c)$ for all $c \in \mathcal V$.

When there is at least one item, the rankings in item 5 force $\mathcal B$ to be finite; the other items assume no finiteness. The rankings need not be chosen uniformly or independently.

## Sources

- D. Karger, E. Lehman, T. Leighton, R. Panigrahy, M. Levine and D. Lewin, "Consistent hashing and random trees: distributed caching protocols for relieving hot spots on the World Wide Web", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing*, 654–663, 1997, Section 4.1 (views, ranged hash functions and families, monotonicity; p. 659) and Section 4.4 ($\pi$-hash functions; p. 660).
