# Which catastrophes to alleviate: benefit–cost ratios against a common hurdle

In the setting of [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md), suppose that every cost function $\tau_j$ is monotone, satisfies the composition property of [composable alleviation costs](composable-alleviation-costs-are-exponential-in-the-probability.md), and has $\tau_j(1) = \tau_j \in (0, 1)$. Then $k_j(p) = p\,k_j$ with $k_j = \log(1 + K_j) > 0$, where $K_j = (1 - \tau_j)^{1-\eta} - 1 > 0$ because $\eta > 1$.

**Theorem.** Let $p^\ast$ maximize $F(p) = \log(1 + \sum_i p_i B_i) - \sum_i p_i k_i$ over $[0, 1]^N$, and put $X = 1 + \sum_i p^\ast_i B_i$. For every $j$:

1. if $B_j/k_j < X$, then $p^\ast_j = 0$;
2. if $B_j/k_j > X$, then $p^\ast_j = 1$;
3. if $0 < p^\ast_j < 1$, then $B_j/k_j = X$.

Hence, if the ratios $B_1/k_1, \dots, B_N/k_N$ are pairwise distinct, at most one catastrophe is partially alleviated: $0 < p^\ast_j < 1$ for at most one $j$.

**Proof.** By [composable alleviation costs](composable-alleviation-costs-are-exponential-in-the-probability.md), each $k_j$ is linear, hence convex and differentiable with $k_j'(p) = k_j$. So [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md) applies. In its coordinate form, with $d_j = B_j/X - k_j$, the maximizer satisfies $d_j \le 0$ if $p^\ast_j < 1$ and $d_j \ge 0$ if $p^\ast_j > 0$. Since $k_j > 0$, $d_j$ has the sign of $B_j/k_j - X$.

1. If $B_j/k_j < X$ then $d_j < 0$, so $p^\ast_j > 0$ is impossible.
2. If $B_j/k_j > X$ then $d_j > 0$, so $p^\ast_j < 1$ is impossible.
3. If $0 < p^\ast_j < 1$ then $d_j \le 0$ and $d_j \ge 0$, so $B_j/k_j = X$.

If two different types $j$ and $l$ were both partially alleviated, part 3 would give $B_j/k_j = X = B_l/k_l$, contradicting distinctness.

The hurdle $X$ depends on the benefits of all catastrophes and on the whole optimal policy; this is how the interdependence of averting decisions appears when alleviation is chosen continuously.

**Remark (all-or-nothing versus partial alleviation).** The ranking by $B_j/k_j$ need not agree with the all-or-nothing choice. Take $N = 2$, $B_1 = 8$, $K_1 = 0.4$, $B_2 = 36$ and $K_2 = 4$, so $k_1 = \log 1.4$ and $k_2 = \log 5$. Then $B_1/k_1 \approx 23.78$ and $B_2/k_2 \approx 22.37$.

- *Partial alleviation.* The point $p^\ast = (1, q)$ with $q = (36/\log 5 - 9)/36 \approx 0.371$ has $X = 9 + 36q = 36/\log 5$. It satisfies the coordinate condition: $d_1 = 8/X - \log 1.4 > 0$ with $p^\ast_1 = 1$, and $d_2 = 0$. Since this $F$ is concave, the sufficiency part of [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md) makes $p^\ast$ a maximizer: catastrophe 1 is fully alleviated and catastrophe 2 alleviated with probability about $0.371$.
- *All or nothing.* With $V(S) = (1 + \sum_{i \in S} B_i)/\prod_{i \in S}(1 + K_i)$ we get $V(\{1\}) = 9/1.4 \approx 6.43$, $V(\{2\}) = 37/5 = 7.4$ and $V(\{1, 2\}) = 45/7 \approx 6.43$. So the best set averts catastrophe 2 alone, the one with the lower benefit–cost ratio.

## Depends on

- [Optimal partial alleviation: the Kuhn–Tucker conditions](optimal-partial-alleviation-and-kuhn-tucker-conditions.md)
- [Composable alleviation costs are exponential in the probability](composable-alleviation-costs-are-exponential-in-the-probability.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.A.2: the analysis of the Kuhn–Tucker conditions under the cost form (22), the three groups of catastrophes by benefit–cost ratio against the hurdle $X = 1 + \sum_i p_i B_i$, the generic case of at most one partially alleviated catastrophe, and footnote 16 (accepted manuscript, PDF page 27, printed page 25). The numbers in the remark were recomputed here from the data of footnote 16.
