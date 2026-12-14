# Floyd–Rivest expected selection

Floyd and Rivest gave a sampling-based selection algorithm that finds the element of rank $k$ among $n$ distinct keys with an expected number of comparisons of $n + \min(k, n - k) + o(n)$, uniformly in $k$, which beats the $(2 + 2\ln 2)n$ of quickselect for the median.

**Theorem (Floyd and Rivest, 1975).** Consider the selection problem: given $n \ge 1$ distinct elements of a totally ordered set, accessible only through pairwise comparisons, and an integer $k$ with $1 \le k \le n$, output the element of rank $k$ (the $k$-th smallest). There is a randomized comparison algorithm (SELECT) and a function $g(n) = o(n)$ such that, for every $n \ge 1$, every $k \in \{1, \dots, n\}$ and every input of $n$ distinct elements, the expected number of comparisons it performs, over its internal random choices only, is at most

$$
n + \min(k, n - k) + g(n),
$$

and it always outputs the correct element.

## Expansion

SELECT draws a random sample of size $s$ (of order $n^{2/3}$ up to logarithmic factors), recursively selects from the sample two elements $u \le v$ whose ranks in the sample bracket the scaled target rank $ks/n$ by a margin of order $\sqrt{s \log n}$, and then compares every remaining element with $u$ and $v$. By choosing which of the two to compare first according to whether $k \le n/2$, each element needs one comparison except those falling on the side of the smaller tail, which accounts for the term $\min(k, n - k)$. With high probability the target lies strictly between $u$ and $v$ and only $o(n)$ elements fall between them; the algorithm then finishes recursively on that small middle set. If the target falls outside $[u, v]$ (a low-probability event), it restarts on the appropriate side, which costs $O(n)$ comparisons with probability $o(1/n)$ and so contributes $o(n)$ to the expectation.

A formal development needs the sample-rank concentration bound for the bracketing elements, the comparison-order trick giving $n + \min(k, n - k)$ for the partitioning phase, and the accounting of recursive and failure costs.

Key unstated prerequisites needed before this node is ready for formalization:

- Concentration of the rank of a sample order statistic in the full set (a hypergeometric or binomial tail bound).
- Correctness of selection by partitioning around two pivots and recursing into the part containing the target rank.
- Linear expected-comparison selection (such as quickselect) for the recursive subproblems and the fallback.

## Depends on

None.

## Proof depends on

- [Expected comparisons of quickselect](expected-comparisons-of-quickselect.md)

## Sources

- R. W. Floyd and R. L. Rivest, "Expected time bounds for selection", *Communications of the ACM* 18(3) (1975), 165–172, [https://doi.org/10.1145/360680.360691](https://doi.org/10.1145/360680.360691) (main result, as stated in the abstract: $n + \min(i, n - i) + o(n)$ comparisons to select the $i$-th smallest of $n$ numbers).
