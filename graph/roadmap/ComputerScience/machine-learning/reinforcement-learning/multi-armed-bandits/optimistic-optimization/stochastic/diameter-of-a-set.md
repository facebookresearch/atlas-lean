# Diameter of a set for a dissimilarity

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$. The *diameter* of a set
$A \subseteq \mathcal X$ is $\operatorname{diam}(A) = \sup_{x, y \in A} \ell(x, y)$, the supremum taken in
$[0, +\infty]$. It may be $+\infty$, and it is $0$ for the empty set. The source writes the same formula for every
subset $A$ of $\mathcal X$, without saying where the supremum is taken.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, the definitions after Definition 2.
