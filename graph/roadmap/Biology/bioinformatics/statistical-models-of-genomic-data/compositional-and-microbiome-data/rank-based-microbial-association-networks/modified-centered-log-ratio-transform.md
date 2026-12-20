# Modified centered log-ratio transform for zero-inflated compositions

**Definition.** Let $x_i=(x_{i1},\ldots,x_{ip})$ be a real vector, let $Z_i=\{j:x_{ij}=0\}$ and $N_i=\{j:x_{ij}\ne0\}$, and let $\varepsilon\in\mathbb R$. If $N_i$ is nonempty, put $\tilde g(x_i)=(\prod_{j\in N_i} x_{ij})^{1/|N_i|}$. This is the geometric mean of the nonzero entries when they are positive. For a negative base, the real power is the real part of the principal complex power; $\log x=\log|x|$ for $x\ne0$, $\log 0=0$, and $x/0=0$. The transform is zero at indices in $Z_i$ and equals $\log(x_{ij}/\tilde g(x_i))+\varepsilon$ at indices in $N_i$:

$$\mathrm{mclr}_\varepsilon(x_i)_j = \begin{cases} 0, & j \in Z_i, \\ \log\{ x_{ij} / \tilde g(x_i) \} + \varepsilon, & j \in N_i. \end{cases}$$

If $N_i$ is empty, the output is the zero vector.

See [Properties of the modified centered log-ratio transform](mclr-spec.md) for scale invariance on nonnegative vectors and the results about the shift and the ordering of entries.

## Remarks

The source's claims beyond the statement above. For compositions with at least one positive entry, Yoon et al. choose a common data-dependent positive shift to put nonzero entries above zeros without changing their order (Section 2.3, Eq. (2) and Fig. 1).

## Sources

- G. Yoon, I. Gaynanova, C. L. Müller, "Microbial Networks in SPRING - Semi-parametric Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data", Frontiers in Genetics 10:516 (2019), Section 2.3 (Eq. 2 and Figure 1: the transform of a composition, the data-driven shift, and the preservation of zeros and of the order of the entries), <https://doi.org/10.3389/fgene.2019.00516> (PMC6563871).
