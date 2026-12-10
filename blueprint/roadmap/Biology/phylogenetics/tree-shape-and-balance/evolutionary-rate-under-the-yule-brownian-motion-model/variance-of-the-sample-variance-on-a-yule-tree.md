# Variance of the sample variance on a Yule tree

This page concerns the sample variance of trait values that evolve by Brownian motion on a Yule tree conditioned on its number of tips. It answers how the variance of the sample variance, scaled by the evolutionary rate, behaves as the number of tips grows.

**Model.** A Yule (pure-birth) tree with birth rate $\lambda$ is conditioned to have $n$ tips at the observation time; along its branches a trait evolves as Brownian motion with variance $\sigma^2$ per unit time from $X_0$, independently after each split. The tip values $X^{(n)}_1,\dots,X^{(n)}_n$ have sample mean $\bar X_n=\frac1n\sum_iX^{(n)}_i$ and sample variance $S_n^2=\frac1{n-1}\sum_i(X^{(n)}_i-\bar X_n)^2$. The *evolutionary rate* is $\rho^2=\sigma^2/\lambda$.

**Theorem.** As $n\to\infty$,
$$\mathrm{Var}(S_n^2/\rho^2)=1+\frac{\pi^2}{6}+O(n^{-1}\log^2n).$$

## Expansion

The variance of $S_n^2$ involves second moments of coalescence times of pairs, triples and quadruples of tips, that is, of the times back to their most recent common ancestors. Combining the limits of these moments gives the limit $1+\pi^2/6$, a non-vanishing variance reflecting the shared deep branches near the root.

## Sources

- Krzysztof Bartoszek and Serik Sagitov, "A consistent estimator of the evolutionary rate", Journal of Theoretical Biology 371 (2015), 69–78, <https://doi.org/10.1016/j.jtbi.2015.01.019>; numbering as in arXiv:1408.5007: Theorem 2.1.
