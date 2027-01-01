# Retrieval below the capacity thresholds of the Hopfield associative memory

Let $n \ge 2$ and $m \ge 1$, and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. The outer-product (Hebbian) matrix has entries $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$; it is $n$ times the zero-diagonal Hebbian matrix of the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md), whose thresholds are $0$. Pattern $\mu$ is *stable* if $x^{(\mu)}_i (T x^{(\mu)})_i > 0$ for every $i \in \{1, \dots, n\}$, that is, if it is a strict fixed point of that network, so the convention for $\operatorname{sgn}(0)$ plays no role. Logarithms are natural.

**Theorem.** Let $m = m(n)$ be positive integers and fix $\varepsilon \in (0, 1)$. As $n \to \infty$,

1. if $m(n) \le (1 - \varepsilon)\, n/(4 \ln n)$ for all large $n$, then the probability that all $m(n)$ patterns are stable tends to $1$;
2. if $m(n) \le (1 - \varepsilon)\, n/(2 \ln n)$ for all large $n$, then the probability that pattern $1$ is stable tends to $1$. This probability is the same for every index $\mu \le m(n)$, so the expected fraction of stable patterns tends to $1$.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Lower-tail Hoeffding inequality for averages](../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md)
- [Bonferroni inequality of odd order for a count](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md)

## Remarks

The source's claims beyond the statement above. The thresholds $n/(2 \ln n)$ and $n/(4 \ln n)$ are the asymptotic capacities: storing more than $1 + \eta$ times them, for a fixed $\eta > 0$, makes the corresponding probability tend to $0$ (abstract, p. 461; Section IX, p. 478).

Other pages state these related results. The behaviour at the thresholds is given by [Stability of one stored pattern near n/(2 ln n) patterns](hopfield-single-pattern-stability-threshold.md) and [Stability of all stored patterns near n/(4 ln n) patterns](hopfield-all-patterns-stability-threshold.md); the converse statements are the planned [Converse capacity bounds for the Hopfield associative memory](hopfield-capacity-converse-bounds.md), and probes at a positive Hamming distance are the planned [Direct attraction of Hamming spheres around stored patterns](hopfield-direct-attraction-of-hamming-spheres.md).

## Expansion

1. A bound on the probability that $x^{(l)}_j (T x^{(l)})_j \le 0$, ties included, valid for every $m \ge 2$, for instance from the [row-sum lemma](hopfield-outer-product-row-sums-as-sign-sums.md) and the [lower-tail Hoeffding inequality](../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md), so that pattern counts outside the range of the [stability-threshold pages](hopfield-single-pattern-stability-threshold.md), such as $m(n) \le n^{3/4}$, are covered.
2. A union bound, through the [Bonferroni inequality of odd order](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md), over the $m(n)\, n$ row sums for statement 1 and over the $n$ row sums of pattern $1$ for statement 2.
3. The two statements above, from a settled source or from a proof reviewed with the change that adds them.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482: the abstract, p. 461; Section VI, p. 470, for fewer than $n/(2 \log n)$ patterns being stable with probability tending to $1$ and the halving of $m$ when all patterns must be stable; and Section IX, p. 478, the consequences of the Big Theorem that $m = n/(2 \log n)$ and $m = n/(4 \log n)$ suffice, in the case $\rho = 0$. Section X, p. 479, states the capacities through $m = (1 - \varepsilon)\, n/(2 \log n)$ and $m = (1 - \varepsilon)\, n/(4 \log n)$. The source does not state the form above for every $m(n)$ below $1 - \varepsilon$ times each threshold; the Expansion lists the missing steps. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
