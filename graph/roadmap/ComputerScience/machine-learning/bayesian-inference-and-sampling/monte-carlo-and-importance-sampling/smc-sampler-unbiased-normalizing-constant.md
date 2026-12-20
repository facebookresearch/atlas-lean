# Sequential Monte Carlo samplers give unbiased normalizing-constant estimates

Run the [sequential Monte Carlo sampler with forward and backward kernels](smc-sampler-with-forward-and-backward-kernels.md) on finite sets $E_0,\dots,E_T$ ($T\ge1$), with unnormalized targets $\gamma_t$, normalizing constants $Z_t>0$, forward kernels $K_t$ and backward kernels $L_{t-1}$ satisfying its absolute-continuity condition, $N\ge1$ particles drawn initially from $\pi_0=\gamma_0/Z_0$, and multinomial resampling at every step $t<T$. Then its normalizing-constant estimate

$$\widehat Z_T=\prod_{t=1}^T\frac1N\sum_{i=1}^Nw_t^i$$

is nonnegative and satisfies $\mathbb E\,\widehat Z_T=Z_T/Z_0$ for every $N\ge1$, including $N=1$. The same holds for the variant started from a law $\eta_0$ with $\eta_0>0$ where $\gamma_0>0$, whose estimate carries the factor $\frac1N\sum_i\gamma_0(X_0^i)/(Z_0\,\eta_0(X_0^i))$ of initial weights.

## Depends on

- [Sequential Monte Carlo sampler with forward and backward kernels](smc-sampler-with-forward-and-backward-kernels.md)

## Proof depends on

- [Sequential Monte Carlo samplers estimate unnormalized integrals without bias](smc-sampler-unbiased-unnormalized-integrals.md)

## Proof outline

Take $t=T$ and $\varphi\equiv1$ in the [identity for unnormalized integrals](smc-sampler-unbiased-unnormalized-integrals.md): since $\widehat Z_{T-1}\,\frac1N\sum_iw_T^i=\widehat Z_T$, it gives $\mathbb E\,\widehat Z_T=Z_T/Z_0$, and $\widehat Z_T\ge0$ because the weights are nonnegative. Naesseth, Lindsten and Schön state this as Proposition 4.1.1 for their Algorithm 3, the standard sequential Monte Carlo method to which Del Moral, Doucet and Jasra's Sec. 3.1 reduces the sampler.

## Related topics

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Remarks

The source's claims beyond the statement above. Naesseth, Lindsten and Schön introduce their Chapter 4 with "We will in this section study particle-based pseudo marginal (PM) methods for several idealized MC methods" (Ch. 4, introduction, p. 63), and of the unbiasedness of the normalization-constant estimate they write: "This will be important for several of the PM methods that we discuss in this chapter." (Sec. 4.1, p. 64).

## Sources

- C. A. Naesseth, F. Lindsten and T. B. Schön, *Elements of sequential Monte Carlo*, Foundations and Trends in Machine Learning 12(3) (2019), 187–306, <https://doi.org/10.1561/2200000074>; read in arXiv:1903.04797v3, numbering of v3, Sec. 4.1, Proposition 4.1.1 (the normalization-constant estimate is nonnegative and unbiased), p. 64, proved in Appendix 4.A for Algorithm 3, which resamples multinomially at each iteration; see also Sec. 2.3, Theorem 2.3.1 with $h_t\equiv1$, p. 32; Ch. 4, introduction, p. 63.
- P. Del Moral, A. Doucet and A. Jasra, *Sequential Monte Carlo samplers*, J. R. Stat. Soc. B 68(3) (2006), 411–436, <https://doi.org/10.1111/j.1467-9868.2006.00553.x>; published version read from the authors' copy <https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf>, Sec. 3.1, pp. 416–417: the sampler is the standard sequential Monte Carlo method for the extended targets $\tilde\gamma_n(x_{1:n})=\gamma_n(x_n)\prod_{k=1}^{n-1}L_k(x_{k+1},x_k)$, whose normalizing constant is $Z_n$, with proposals $K_n$ and incremental weights (12); Sec. 3.2.1, the estimate (14) of $Z_n/Z_{n-1}$ and the product of such estimates for $Z_n/Z_1$.
