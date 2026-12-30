# Converse capacity bounds for the Hopfield associative memory

Let $n \ge 2$ and $m \ge 1$, and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. The outer-product (Hebbian) matrix has entries $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$; it is $n$ times the zero-diagonal Hebbian matrix of the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md), whose thresholds are $0$. Pattern $\mu$ is *stable* if $x^{(\mu)}_i (T x^{(\mu)})_i > 0$ for every $i \in \{1, \dots, n\}$. Logarithms are natural.

McEliece, Posner, Rodemich and Venkatesh (1987) state the following converses. Let $m = m(n)$ be positive integers and fix $\eta > 0$. As $n \to \infty$,

1. if $m(n) \ge (1 + \eta)\, n/(2 \ln n)$ for all large $n$, then the expected number of stable patterns is $o(m(n))$, that is, the probability that pattern $1$ is stable tends to $0$;
2. if $m(n) \ge (1 + \eta)\, n/(4 \ln n)$ for all large $n$, then the probability that all $m(n)$ patterns are stable tends to $0$.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

- [Stability of one stored pattern near n/(2 ln n) patterns in the Hopfield associative memory](hopfield-single-pattern-stability-threshold.md)
- [Stability of all stored patterns near n/(4 ln n) patterns in the Hopfield associative memory](hopfield-all-patterns-stability-threshold.md)
- [Probability of a row-sum violation in the outer-product Hopfield memory](hopfield-row-sum-violation-probability.md)
- [Asymptotic independence of row-sum violations in the outer-product Hopfield memory](hopfield-row-sum-violations-asymptotic-independence.md)

## Remarks

Other pages state these related results. Below the thresholds, [Retrieval below the capacity thresholds of the Hopfield associative memory](mceliece-posner-rodemich-venkatesh-capacity-of-the-hopfield-associativ.md) gives the matching positive statements, so that $n/(2 \ln n)$ and $n/(4 \ln n)$ are the asymptotic capacities.

## Expansion

1. Pattern counts just above each threshold: the source's proof takes the Big Theorem with a parameter $t$ that grows with $n$ ($t = n^{\eta}$ for the first statement, $t = n^{2\eta}$ for the second) instead of a fixed $t$; this needs the row-sum lemmas with the matching uniformity in $t$.
2. All larger pattern counts: a comparison between different numbers of patterns, in a form valid for both parities of $n$, replacing the source's remark after Lemma 1 that more patterns make row-sum violations more likely.
3. The two statements above.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section IX, the converse parts 1) and 2) and their proofs, p. 478, in the case $\rho = 0$ and zero diagonal ($g = 1$), and the remark on comparing pattern counts after the proof of Lemma 1, Section VIII, p. 472. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
