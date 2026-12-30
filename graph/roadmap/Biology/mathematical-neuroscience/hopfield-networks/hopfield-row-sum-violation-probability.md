# Probability of a row-sum violation in the outer-product Hopfield memory

Let $n, m \ge 1$ and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. Let $T$ be the outer-product matrix, $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$, and put $S^{(l)}_j = x^{(l)}_j (T x^{(l)})_j$ as on the page on [row sums as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md), so that pattern $l$ is stable exactly when $S^{(l)}_j > 0$ for every $j$. Write $p_1 = p_1(n, m) = P(S^{(l)}_j < 0)$, which does not depend on $j$ or $l$.

**Lemma.** Let $m = m(n)$ be positive integers with $m(n)/n \to 0$ and $m(n)/\sqrt{n} \to \infty$ as $n \to \infty$. Then

$$
p_1(n, m(n)) \sim \frac{1}{\sqrt{2\pi}} \sqrt{\frac{m}{n}}\, \exp\Big(-\frac{n}{2m}\Big) \qquad (n \to \infty),
$$

that is, the ratio of the two sides tends to $1$.

## Depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Normal approximation for binomial counts in the moderate-deviation range](binomial-normal-approximation-in-the-moderate-deviation-range.md)
- [The standard normal tail is asymptotic to its density divided by the threshold](../../../InformationTheory/not-yet-classified/part-02/normal-tail-mills-sandwich.md)

## Remarks

The source's claims beyond the statement above. Lemma 1 is stated more generally, for a state at Hamming distance $\rho n$ from a pattern ($0 \le \rho < 1/2$) and for the matrix that keeps the diagonal entries $m$, with $n$ replaced by $n(1 - 2\rho)^2$ and an extra term in the exponent, (8.3); there $p_1$ also bounds the probability of a step in the wrong direction at any state within distance $\rho n$ (Section VIII, p. 472).

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section VIII, Lemma 1, (8.3), p. 472, in the case $\rho = 0$ and zero diagonal ($g = 1$), whose hypothesis $m \ge C(n)$ with $C(n)/\sqrt{n} \to \infty$ is the condition $m(n)/\sqrt{n} \to \infty$ above. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
