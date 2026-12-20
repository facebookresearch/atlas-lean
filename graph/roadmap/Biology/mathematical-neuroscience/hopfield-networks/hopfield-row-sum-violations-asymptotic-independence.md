# Asymptotic independence of row-sum violations in the outer-product Hopfield memory

Let $n, m \ge 1$ and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. Let $T$ be the outer-product matrix, $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$, put $S^{(l)}_j = x^{(l)}_j (T x^{(l)})_j$ as on the page on [row sums as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md), and let $p_1 = P(S^{(l)}_j < 0)$ be the [row-sum violation probability](hopfield-row-sum-violation-probability.md).

To distinct pairs $(j_1, l_1), \dots, (j_q, l_q)$ in $\{1, \dots, n\} \times \{1, \dots, m\}$ associate the bipartite graph whose vertices of the first kind are the distinct values among $j_1, \dots, j_q$, whose vertices of the second kind are the distinct values among $l_1, \dots, l_q$, and which has one edge from $j_h$ to $l_h$ for each $h$.

**Lemma.** Fix $\sigma$ with $3/4 < \sigma < 1$ and let $m = m(n)$ be positive integers with $m(n)/n \to 0$ and $m(n) \ge n^{\sigma}$ for all large $n$. Fix $q \ge 1$, and for each $n$ choose $q$ distinct pairs $(j_h, l_h)$ whose bipartite graph has no cycle. Then, as $n \to \infty$,

$$
P\big(S^{(l_1)}_{j_1} < 0, \dots, S^{(l_q)}_{j_q} < 0\big) \sim p_1^{\,q},
$$

that is, the ratio of the two sides tends to $1$.

## Depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Probability of a row-sum violation in the outer-product Hopfield memory](hopfield-row-sum-violation-probability.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Probability of a row-sum violation in the outer-product Hopfield memory](hopfield-row-sum-violation-probability.md)
- [Normal approximation for binomial counts in the moderate-deviation range](binomial-normal-approximation-in-the-moderate-deviation-range.md)
- [The standard normal tail is asymptotic to its density divided by the threshold](../../../InformationTheory/not-yet-classified/part-02/normal-tail-mills-sandwich.md)

## Remarks

The source's claims beyond the statement above. Lemma 2 is stated more generally, for a state at Hamming distance $\rho n$ from a pattern ($0 \le \rho < 1/2$), with $p_1^{\,q}$ an asymptotic upper bound when the distance is at most $\rho n$ (Section VIII, p. 473). When the graph has no cycle, the $q$ products $x^{(r)}_{j_h} x^{(l_h)}_k$ for fixed $k \notin \{j_1, \dots, j_q\}$ and $r \notin \{l_1, \dots, l_q\}$ are independent (Section VIII, p. 473, Fig. 7).

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section VIII, Lemma 2, (8.4), p. 473, with its proof on pp. 473–476, in the case $\rho = 0$ and zero diagonal ($g = 1$); the hypothesis there is that of Lemma 1 with $C(n) = n^{\sigma}$. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
