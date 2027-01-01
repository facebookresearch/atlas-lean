# Profiling the edge lengths reduces the qpGraph fit to the admixture weights

Let $\iota$ and $E$ be finite sets (the statistics of a basis and the edges of a graph), let $f\in\mathbb R^\iota$ be the estimated statistics, let $Q$ be a real $\iota\times\iota$ matrix, and let $S_1$ be the [score](score-s1.md) with covariance $Q$ and estimated statistics $f$. Let $A$ be a nonempty set (the admixture weights allowed) and $\Lambda\subseteq\mathbb R^E$ a nonempty set (the edge lengths allowed). For each $\alpha\in A$ let $B(\alpha)$ be a real $\iota\times E$ matrix, so that, for weights $\alpha$ and lengths $\ell\in\mathbb R^E$, the predicted statistics are $B(\alpha)\ell$. Then:

1. for each $\alpha\in A$, the map $\ell\mapsto S_1(B(\alpha)\ell)$ is a polynomial of degree at most $2$ in the coordinates of $\ell$;
2. with the profiled score

    $$P(\alpha)=\sup_{\ell\in\Lambda}S_1(B(\alpha)\ell)\in(-\infty,+\infty],$$

    the joint supremum equals the supremum of the profile, both taken in $(-\infty,+\infty]$:

    $$\sup_{(\alpha,\ell)\in A\times\Lambda}S_1(B(\alpha)\ell)=\sup_{\alpha\in A}P(\alpha);$$

3. a pair $(\alpha_*,\ell_*)\in A\times\Lambda$ maximizes $S_1(B(\alpha)\ell)$ over $A\times\Lambda$ if and only if $\alpha_*$ maximizes $P$ over $A$ and $\ell_*$ attains the profile at $\alpha_*$, that is $S_1(B(\alpha_*)\ell_*)=P(\alpha_*)$.

No condition on $Q$, on the matrices $B(\alpha)$ or on the sets $A$ and $\Lambda$ beyond nonemptiness is needed. When $Q$ is singular, the score's convention makes $S_1$ identically $0$, and every pair is a maximizer. When $E$ is empty, $\mathbb R^E$ has one element and $\Lambda$ is that one-point set; when $\iota$ is empty, $S_1$ is identically $0$.

## Remarks

The source's claims beyond the statement above. For fixed admixture weights the source finds the best edge lengths with linear algebra, and it notes that the [score S2](score-s2.md) is likewise a quadratic function of the edge lengths, so the same two-stage fit applies to it. It searches over the weights with a simplex routine from a commercial numerical library, and it recommends the program only when the number of populations is moderate ([Patterson et al., *Ancient admixture in human history* (Materials and Methods, "Admixture graph fitting", paragraph after eq. (7))][patterson2012ancient]).

## Depends on

- [The qpGraph score S1](score-s1.md)

## Proof depends on

None.

## Related

- [qpGraph design matrix of basis f4 statistics](design-matrix.md)
- [Predicted f4 statistics are linear in the edge lengths](f4-eq-design-matrix-mul-vec.md)
- [Maximizer of the score S1 over nonnegative edge lengths](is-constrained-maximizer.md)
- [A constrained maximizer exists for every positive definite covariance](exists-is-constrained-maximizer.md)

## Sources

- [N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck, T. Webster, D. Reich, *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093 (Materials and Methods, "Admixture graph fitting", eq. (6) and the paragraph after eq. (7))][patterson2012ancient]: the score $S_1$, predicted statistics determined by the graph's edge lengths and admixture weights, the fact that for fixed weights the score is a quadratic function of the edge lengths, and the two-stage fit in which the weights are chosen last. The general form (arbitrary nonempty sets $A$ and $\Lambda$, any matrices $Q$ and $B(\alpha)$, suprema in $(-\infty,+\infty]$, and the maximizer characterization in item 3) and the degenerate cases are this page's precise form of that two-stage fit.
