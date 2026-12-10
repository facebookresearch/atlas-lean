# Unbiased estimator of the evolutionary rate

This page concerns estimating the evolutionary rate of a trait that evolves by Brownian motion on an unknown Yule tree with a given number of tips, using only the sample variance of the tip values. It gives the mean of the sample variance and the rescaling of it that removes its bias.

**Model.** A Yule (pure-birth) tree with birth rate $\lambda$ is conditioned to have $n$ tips at the observation time; along its branches a trait evolves as Brownian motion with variance $\sigma^2$ per unit time from $X_0$, independently after each split. The tip values $X^{(n)}_1,\dots,X^{(n)}_n$ have sample mean $\bar X_n=\frac1n\sum_iX^{(n)}_i$ and sample variance $S_n^2=\frac1{n-1}\sum_i(X^{(n)}_i-\bar X_n)^2$. The *evolutionary rate* is $\rho^2=\sigma^2/\lambda$. Let $H_n=\sum_{k=1}^n1/k$.

**Theorem.** $\mathbb{E}S_n^2=\big(\tfrac{n+1}{n-1}H_n-\tfrac{2n}{n-1}\big)\rho^2$, so
$$R_n^2=\Big(\frac{n+1}{n-1}H_n-\frac{2n}{n-1}\Big)^{-1}S_n^2$$
is an unbiased estimator of $\rho^2$.

## Expansion

Conditionally on the tree, $(n-1)S_n^2/\sigma^2$ is a quadratic form in the shared branch lengths: the covariance of two tips equals the time from the root to their most recent common ancestor, so $\mathbb{E}[S_n^2\mid\text{tree}]$ is $\sigma^2$ times the average pairwise coalescence depth. Averaging over the Yule tree, whose depths are expressed through harmonic numbers, gives the bias factor, which grows like $\log n$ because the tree height does.

## Sources

- Krzysztof Bartoszek and Serik Sagitov, "A consistent estimator of the evolutionary rate", Journal of Theoretical Biology 371 (2015), 69–78, <https://doi.org/10.1016/j.jtbi.2015.01.019>; numbering as in arXiv:1408.5007: Section 2, Eq. (1).
