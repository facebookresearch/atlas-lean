# Simulation-based composite likelihood of the site frequency spectrum

Let $I$ be a finite set of segregating frequency classes, let $Z \ge 1$ be an integer, and take real entries $t_{k,i}$ for $1 \le k \le Z$ and $i \in I$. In the application they represent nonnegative branch lengths in $Z$ coalescent trees simulated under demographic parameters $\theta$. For one population with $n$ sampled sequences the classes are the derived-allele counts $1, \dots, n-1$; for two populations they are the count pairs other than the two globally monomorphic corners. Write $T_k = \sum_i t_{k,i}$. The pooled class fraction is

$$\hat p_i = \frac{\sum_{k=1}^Z t_{k,i}}{\sum_{k=1}^Z T_k},$$

with $\hat p_i = 0$ when the pooled total length is $0$. For a monomorphic weight $q \in \mathbb R$, give the monomorphic cell the weight $q$ and class $i$ the weight $(1 - q)\,\hat p_i$. For observed nonnegative integer counts, $m_0$ monomorphic sites and $m_i$ sites in class $i$, the **composite likelihood** is the product of the cell weights raised to their counts,

$$CL = q^{m_0}\prod_i \big((1 - q)\,\hat p_i\big)^{m_i} = q^{m_0}\,(1 - q)^{S}\prod_i \hat p_i^{\,m_i}, \qquad S = \sum_i m_i,$$

the second form being its [factorization](composite-likelihood-factorization.md). With $L$ sites in all, $m_0 = L - S$ and $S$ is the number of segregating sites.

The product is an algebraic definition for arbitrary real entries and $q$. For nonnegative entries, positive pooled total length and $0\le q\le1$, the cell weights are [nonnegative](cell-mass-nonneg.md) and [sum to one](sum-cell-mass.md). When the pooled total is zero, the segregating weights vanish and the weights sum to one exactly when $q=1$. A zero count contributes a factor of $1$, including when the cell weight is zero.

## Related topics

- [Pooled fraction as a ratio of means](pooled-fraction-eq-ratio-of-means.md): the raw simulated ratio is the empirical mean class length divided by the empirical mean total length. It does not apply a numerical floor to an unobserved class.
- [Normalized ratios of expected branch lengths](sum-expected-length-ratios.md): under the genealogy law at $\theta$, write $t_i$ for the class lengths and $T=\sum_i t_i$. If the class lengths are integrable and $\mathbb E_\theta T>0$, the ratios $p_i=\mathbb E_\theta t_i/\mathbb E_\theta T$ sum to one. These are the working segregating proportions, not an assertion about the exact conditional class probabilities at a finite mutation rate.
- [Zero count under a Poisson mixture](poisson-mixture-zero.md): for measurable nonnegative $T$ and rate $\mu\ge0$ per site, a Poisson count of mean $\mu T$ is zero with conditional probability $e^{-\mu T}$. Averaging over genealogies gives $P_0(\theta)=\mathbb E_\theta[e^{-\mu T}]$.
- [Exponential of the mean versus mean of exponentials](exp-mean-le-mean-no-mutation.md): the simulation estimate $\hat P_0=Z^{-1}\sum_k e^{-\mu T_k}$ is at least $e^{-\mu \bar T}$, where $\bar T=Z^{-1}\sum_k T_k$. The latter is a further plug-in approximation. Using $q=P_0$ (or its estimate) in the count product gives the source's form up to a count-only coefficient.
- [Derivative at zero mutation rate](has-deriv-at-cell-mass-zero.md): with $q=\hat P_0$ and a positive pooled total length, the derivative at $\mu=0$ of the class weight $(1-q)\hat p_i$ is the empirical mean class length $Z^{-1}\sum_k t_{k,i}$.

## Sources

- L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa, M. Foll, "Robust Demographic Inference from Genomic and SNP Data", PLoS Genetics 9 (2013), e1003905, Methods, Equations (1)–(4), <https://doi.org/10.1371/journal.pgen.1003905> (PMC3812088).
