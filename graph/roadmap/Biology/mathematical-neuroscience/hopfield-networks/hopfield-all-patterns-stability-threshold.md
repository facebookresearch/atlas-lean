# Stability of all stored patterns near n/(4 ln n) patterns in the Hopfield associative memory

Let $n \ge 2$ and $m \ge 1$, and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. The outer-product (Hebbian) matrix has entries $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$; it is $n$ times the zero-diagonal Hebbian matrix of the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md), whose thresholds are $0$. Pattern $\mu$ is *stable* if $x^{(\mu)}_i (T x^{(\mu)})_i > 0$ for every $i \in \{1, \dots, n\}$, that is, if it is a strict fixed point of that network. Logarithms are natural.

**Theorem.** Fix $t > 0$ and let $m = m(n)$ be positive integers such that, as $n \to \infty$,

$$
m(n) = \frac{n}{4 \ln n} \Big[ 1 + \frac{\frac32 \ln \ln n + \ln\big(8 t \sqrt{2\pi}\big)}{2 \ln n} + o\Big(\frac{1}{\ln n}\Big) \Big].
$$

Then the probability that all $m(n)$ patterns $x^{(1)}, \dots, x^{(m(n))}$ are stable tends to $e^{-t}$ as $n \to \infty$.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Probability of a row-sum violation in the outer-product Hopfield memory](hopfield-row-sum-violation-probability.md)
- [Asymptotic independence of row-sum violations in the outer-product Hopfield memory](hopfield-row-sum-violations-asymptotic-independence.md)
- [Bonferroni inequality of odd order for a count](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md)
- [Bonferroni inequality of even order for a count](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/indicator-le-bonferroni.md)
- [Poisson limit from Bonferroni bounds and factorial moments](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/tendsto-of-bonferroni.md)

## Remarks

The source's claims beyond the statement above. The Big Theorem, part 2), is stated more generally: for a radius $\rho n$ with $0 \le \rho < 1/2$ it gives the probability that almost all vectors within the Hamming spheres of radius $\rho n$ around all the patterns are directly attracted to them, with $m(n)$ multiplied by $(1 - 2\rho)^2$ and the extra terms $(1 - 2\rho)(1 - g) - 2 \ln(1 - 2\rho)$ of (9.2), where $g = 0$ is the matrix that keeps the diagonal entries $m$ (Section IX, pp. 476–477). The event that some $(T x^{(\mu)})_i$ is $0$ has very low probability and is ignored (Section VIII, p. 471).

Other pages state these related results. With $m(n)$ below $(1 - \varepsilon)\, n/(4 \ln n)$ the probability that all patterns are stable tends to $1$: [Retrieval below the capacity thresholds of the Hopfield associative memory](mceliece-posner-rodemich-venkatesh-capacity-of-the-hopfield-associativ.md).

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section IX, the Big Theorem, part 2), (9.2), pp. 476–477, with its proof on pp. 477–478, in the case $\rho = 0$ and zero diagonal ($g = 1$). <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
