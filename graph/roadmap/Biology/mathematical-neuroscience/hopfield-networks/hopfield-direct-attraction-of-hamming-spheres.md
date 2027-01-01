# Direct attraction of Hamming spheres around stored patterns in the Hopfield associative memory

Let $n \ge 2$ and $m \ge 1$, and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. The outer-product (Hebbian) matrix has entries $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$; it is $n$ times the zero-diagonal Hebbian matrix of the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md), whose thresholds are $0$. Fix $0 \le \rho < 1/2$ and take $\rho n$ to be an integer. A probe $y \in \{-1, 1\}^n$ is *directly attracted* to $x^{(\mu)}$ if $x^{(\mu)}_i (T y)_i > 0$ for every $i$, so that one synchronous update of $y$ gives $x^{(\mu)}$ and an asynchronous update of any one coordinate of $y$ sets it to the matching coordinate of $x^{(\mu)}$. Logarithms are natural.

McEliece, Posner, Rodemich and Venkatesh (1987) extend the stability thresholds to probes at Hamming distance at most $\rho n$ from a pattern, for a fixed $t > 0$:

1. if

    $$
    m(n) = (1 - 2\rho)^2 \frac{n}{2 \ln n} \Big[ 1 + \frac{\frac12 \ln \ln n + \ln(t \sqrt{4\pi})}{\ln n} + o\Big(\frac{1}{\ln n}\Big) \Big],
    $$

    then the expected number of patterns whose Hamming sphere of radius $\rho n$ is almost entirely directly attracted to the pattern is asymptotic to $m(n)\, e^{-t}$;
2. if

    $$
    m(n) = (1 - 2\rho)^2 \frac{n}{4 \ln n} \Big[ 1 + \frac{\frac32 \ln \ln n - 2 \ln(1 - 2\rho) + \ln(8 t \sqrt{2\pi})}{2 \ln n} + o\Big(\frac{1}{\ln n}\Big) \Big],
    $$

    then the probability that almost all vectors within the Hamming spheres of radius $\rho n$ around all the patterns are directly attracted to them tends to $e^{-t}$.

Komlós and Paturi (1988) study the radius of the domains of attraction and the convergence times in this model (not read; unverified).

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md)
- [Bonferroni inequality of odd order for a count](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md)
- [Bonferroni inequality of even order for a count](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/indicator-le-bonferroni.md)
- [Poisson limit from Bonferroni bounds and factorial moments](../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/tendsto-of-bonferroni.md)

## Remarks

Other pages state these related results. For $\rho = 0$ the two statements are [Stability of one stored pattern near n/(2 ln n) patterns](hopfield-single-pattern-stability-threshold.md) and [Stability of all stored patterns near n/(4 ln n) patterns](hopfield-all-patterns-stability-threshold.md).

## Expansion

1. A precise event for a sphere that is almost entirely directly attracted: the source's proof bounds the probability that a random vector at distance $\rho n$ from $x^{(1)}$, with the changed coordinates chosen independently of the patterns, is not directly attracted, and a vector at a smaller distance only does better.
2. The row-sum violation probability and its asymptotic independence for a state at distance $\rho n$ (the general forms of Lemmas 1 and 2 of the source, (8.2)–(8.4)), as pages beside the case $\rho = 0$.
3. The two statements above.
4. The source's extension to eventual rather than direct convergence (Section X), which would remove the factor $(1 - 2\rho)^2$ and which the source describes as not yet fully rigorous, only from a settled complete proof.
5. The domains of attraction and convergence times of Komlós and Paturi as separate statements, once that source is read.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section V, direct attraction, p. 467; Section VIII, (8.2)–(8.4), pp. 472–473; Section IX, the Big Theorem, (9.1)–(9.2), pp. 476–478; Section X, pp. 478–479, and the road map on p. 464. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
- J. Komlós and R. Paturi, Convergence results in an associative memory model, Neural Networks 1 (1988), 239–250 (not read; unverified). <https://doi.org/10.1016/0893-6080(88)90029-9>
