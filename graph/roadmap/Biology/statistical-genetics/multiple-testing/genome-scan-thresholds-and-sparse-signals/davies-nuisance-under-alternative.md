# Davies' bound for tests with a nuisance parameter present only under the alternative

For a chi-square process built from Gaussian processes, as arises when a nuisance parameter such as a locus position is identified only under the alternative, the probability that its supremum exceeds $c$ is at most the pointwise chi-square tail plus an explicit Rice upcrossing term.

Let $Z_1,\dots,Z_s$ ($s\ge1$) be independent copies of a centered Gaussian process on $[L,U]$ with unit variance and continuously differentiable paths, let $\lambda_2(\theta)=\operatorname{Var}Z_1'(\theta)$ be continuous and positive, let $X(\theta)=\sum_{k=1}^sZ_k(\theta)^2$, so that $X(\theta)\sim\chi^2_s$ for each $\theta$, and let $V=\sqrt{2/\pi}\int_L^U\sqrt{\lambda_2(\theta)}\,d\theta$, the expected total variation of $Z_1$.

**Theorem (Davies, 1977, 1987).** Under the hypotheses above, for every $c>0$,

$$
\Pr\Bigl(\sup_{L\le\theta\le U}X(\theta)>c\Bigr)\le\Pr(\chi^2_s>c)+V\,\frac{c^{(s-1)/2}e^{-c/2}\,2^{-s/2}}{\Gamma(s/2)}.
$$

The second term is the expected number of upcrossings of level $c$ by $X$ (Rice's formula). In genome scans $X$ is the limiting score chi-square process, and the bound gives approximate p-values without permutation.

## Depends on

None.

## Proof depends on

- [Increments of a centred Gaussian process](../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/measure-real-abs-sub-ge-le-of-is-gaussia.md)
- [Wilks' theorem, supremum form](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-i-sup-lo.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Score process indexed by the nuisance parameter.
2. Upcrossing (Rice) bound for the supremum.
3. Approximate p-values for sup statistics.

## Sources

- [R. B. Davies, *Hypothesis testing when a nuisance parameter is present only under the alternative*, Biometrika 64 (1977), 247-254](https://doi.org/10.1093/biomet/64.2.247)
- [R. B. Davies, *Hypothesis testing when a nuisance parameter is present only under the alternative*, Biometrika 74 (1987), 33-43](https://doi.org/10.1093/biomet/74.1.33)
