# Some small subquery shifts the mean if its local component is large

Let $f$ be a real response on $n$ coordinates, each generated independently from a
finite uniform seed by its own map (empty averages count as zero). At input $x$, write
$m_T(x)$ for the mean of $f$ with $T$ fixed to $x$ and the rest redrawn. Fix an input-dependent
nonempty set $S(x)$ of size at most $k$. Its local component is the alternating sum of
these means over subsets of $S(x)$, with sign positive at the full set. For any $t>0$,
wherever its magnitude is at least $(2^k-1)t$, a nonempty subquery changes the global
mean by at least $t$. Under the original product law, one fixed direction of change (up
or down) occurs with at least half the probability of that large-component event.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, the displayed restriction argument concluding Bourgain’s Sharp Threshold Theorem, p. 312, and the inclusion–exclusion formula in the proof of Theorem 8.35, p. 218. The book states this step with $\exp(-O(K^2))$ bounds for Boolean $f$; the explicit threshold $(2^k-1)t$ and the version for real responses on arbitrary finite generators are proved here.
