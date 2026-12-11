# Exponentially many entries are needed when the loss is 1/n

There are $c > 0$ and $N$ such that, for every $n \ge N$, no menu size smaller than $2^{cn}$ is enough for $n$ items and loss $1/n$; that is, the revenue approximation complexity satisfies $C(n, 1/n) \ge 2^{cn}$. For loss $1/n$, menus need exponentially many entries in the number of items. The loss shrinks with $n$ here; for a fixed loss $\varepsilon$, whether $C(n, \varepsilon)$ is bounded by a polynomial in $n$ is the question the source poses as its Open Problem 1.6.

The source proves it with the product distribution $F^{(n)}$ on $\mathbb{R}_+^n$ under which the $n$ values are independent and each is $0$ or $1$ with probability $1/2$. Then $\mathrm{Rev}(F^{(n)}) = n/2$: posting the price $1$ on every item earns the expected total value $n/2$, and by individual rationality no mechanism earns more. For all large $n$, no IC and IR mechanism with at most $2^{n/10}$ entries other than the null entry earns at least $(1 - \tfrac{1}{10n}) \cdot \tfrac{n}{2}$ from $F^{(n)}$.

## Proof sketch

Identify a type with the set $S \subseteq [n]$ of items it values at $1$, and say that $S$ pays full price if it pays more than $|S| - 1/2$. Consider a mechanism with at most $2^{n/10}$ entries and revenue at least $n/2 - 1/20$. Each type pays at most $|S|$, by individual rationality, and a type that does not pay full price pays at most $|S| - 1/2$, so at most a tenth of the $2^n$ types fail to pay full price.

Draw $T \subseteq [n]$ uniformly and an independent uniform item $i$, and let $T'$ be $T$ with membership of $i$ flipped. Each of $T$ and $T'$ is uniform, so both pay full price with probability at least $4/5$. Let $S_0 = T \setminus \{i\}$ and $S_1 = T \cup \{i\}$, the same two sets sorted by inclusion. Neither is uniform, but each gives any event at most twice its uniform probability. Given $S_0$, the item $i$ is uniform among the items outside $S_0$.

Call an entry tiny if at most $2^{0.8n}$ full-price types choose it. There are at most $2^{n/10} + 1$ entries, the null entry included, so the tiny entries are chosen by at most $2^{0.9n + 1}$ full-price types, and $S_0$ pays full price and chooses a tiny entry with probability at most $4 \cdot 2^{-0.1n}$. Suppose $S_0$ pays full price and chooses a non-tiny entry $e$. By individual rationality, $e$ allocates every item of every full-price type that chooses it with probability greater than $1/2$. Let $U$ be the set of items that $e$ allocates with probability greater than $1/2$; more than $2^{0.8n}$ full-price types are subsets of $U$, so $|U| > 0.8n$. If $i \in U$, then $S_1 \subseteq U$, and $e$ gives $S_1$ utility greater than $1/2$, so by incentive compatibility $S_1$ does not pay full price. Since $S_0 \subseteq T$, Hoeffding's inequality for the $n$ independent indicators of $T$ bounds the probability that $|S_0| > 0.6n$ by $2 e^{-0.02 n}$. When $|S_0| \le 0.6n$, the item $i$ lies outside $U$ with probability less than $0.2n/(0.4n) = 1/2$. So both $S_0$ and $S_1$ pay full price with probability at most $1/2 + 2e^{-0.02n} + 4 \cdot 2^{-0.1n}$, which is less than $3/5$ for large $n$: a contradiction.

For large $m$, the argument on $m$ items therefore gives a non-strict upper bound on the **supremum**: $\mathrm{Rev}_{2^{m/10}}(F^{(m)}) \le m/2 - 1/20$. A strictly stronger accuracy requirement is enough to finish; no compactness or maximum is needed.

For all sufficiently large $N$, put $m=\lfloor N/20\rfloor$ and pad this instance with $N-m$ items of value zero. Extending an entry by zero allocation on the added items, or projecting an entry onto the original items, preserves every realized utility and price; projection can only decrease the number of distinct entries. The two instances therefore have the same bounded and unrestricted revenue suprema. The $N$-item target is $(1-1/N)m/2 \ge m/2-1/40$, strictly above the upper bound. Thus $C(N,1/N)>2^{m/10}\ge 2^{N/200-1/10}\ge 2^{N/400}$ for all sufficiently large $N$. The slack from padding by a factor of twenty rather than ten avoids inferring a strict bound for a supremum from strict bounds on individual mechanisms.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md)

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Theorem 1.5 and §4 with footnotes 35–37; also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
