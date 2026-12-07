# Rate estimator: consistency and standard error

This page concerns how precise the rescaled sample-variance estimator of the evolutionary rate is under the Yule–Brownian-motion model when the number of tips grows. It answers whether the estimator converges to the rate, and how to approximate its standard error.

**Model.** A Yule (pure-birth) tree with birth rate $\lambda$ is conditioned to have $n$ tips at the observation time; along its branches a trait evolves as Brownian motion with variance $\sigma^2$ per unit time from $X_0$, independently after each split. The tip values $X^{(n)}_1,\dots,X^{(n)}_n$ have sample mean $\bar X_n=\frac1n\sum_iX^{(n)}_i$ and sample variance $S_n^2=\frac1{n-1}\sum_i(X^{(n)}_i-\bar X_n)^2$. The *evolutionary rate* is $\rho^2=\sigma^2/\lambda$. Let $H_n=\sum_{k=1}^n1/k$, and let
$$R_n^2=\Big(\frac{n+1}{n-1}H_n-\frac{2n}{n-1}\Big)^{-1}S_n^2$$
be the estimator of $\rho^2$. Here $\gamma\approx0.577$ is Euler's constant, $\log$ is the natural logarithm, and $\mathrm{SE}(R_n^2)$ is the standard error (estimated standard deviation) of $R_n^2$.

**Theorem.** $\mathrm{Var}(R_n^2/\rho^2)=\frac{1+\pi^2/6}{(\log n+\gamma-2)^2}+O(n^{-1})$ with $\gamma$ Euler's constant, so $R_n^2$ is consistent, and
$$\mathrm{SE}(R_n^2)\approx\sqrt{1+\pi^2/6}\;\frac{R_n^2}{\log n+\gamma-2}\approx\frac{1.626}{\log n-1.423}\,R_n^2 .$$

## Expansion

The bias factor $\frac{n+1}{n-1}H_n-\frac{2n}{n-1}$ grows like $\log n$ because the tree height does.

## Sources

- Krzysztof Bartoszek and Serik Sagitov, "A consistent estimator of the evolutionary rate", Journal of Theoretical Biology 371 (2015), 69–78, <https://doi.org/10.1016/j.jtbi.2015.01.019>; numbering as in arXiv:1408.5007: Section 2, Eq. (2) and the display before it.
