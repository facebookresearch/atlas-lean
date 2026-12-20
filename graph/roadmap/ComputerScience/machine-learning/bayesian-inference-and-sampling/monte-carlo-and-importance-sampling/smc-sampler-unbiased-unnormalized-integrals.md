# Sequential Monte Carlo samplers estimate unnormalized integrals without bias

Run the [sequential Monte Carlo sampler with forward and backward kernels](smc-sampler-with-forward-and-backward-kernels.md) on finite sets $E_0,\dots,E_T$, with unnormalized targets $\gamma_t$, normalizing constants $Z_t>0$, $\pi_t=\gamma_t/Z_t$, forward kernels $K_t$ and backward kernels $L_{t-1}$ satisfying its absolute-continuity condition, $N\ge1$ particles, particles $X_t^i$, weights $w_t^i$ and estimates $\widehat Z_t$. Then for every $t\in\{1,\dots,T\}$ and every function $\varphi:E_t\to\mathbb R$

$$\mathbb E\Bigl[\widehat Z_{t-1}\,\frac1N\sum_{i=1}^N\varphi(X_t^i)\,w_t^i\Bigr]=\frac1{Z_0}\sum_{x\in E_t}\gamma_t(x)\,\varphi(x)=\frac{Z_t}{Z_0}\,\pi_t(\varphi),$$

where $\pi_t(\varphi)=\sum_x\pi_t(x)\varphi(x)$. The same holds for the variant started from a law $\eta_0$, with its estimates $\widehat Z_{t-1}$, which include the initial factor $\frac1N\sum_iw_0^i$.

## Depends on

- [Sequential Monte Carlo sampler with forward and backward kernels](smc-sampler-with-forward-and-backward-kernels.md)

## Proof depends on

- [Multinomial resampling preserves weighted means in expectation](multinomial-resampling-preserves-weighted-means.md)
- [Change of measure for importance weights](integral-weight-mul.md)

## Proof outline

By Del Moral, Doucet and Jasra's Sec. 3.1, the sampler is the standard sequential Monte Carlo method, Naesseth, Lindsten and Schön's Algorithm 3, for the extended targets on $E_0\times\cdots\times E_t$

$$\tilde\gamma_t(x_{0:t})=\frac1{Z_0}\,\gamma_t(x_t)\prod_{k<t}L_k(x_{k+1},x_k),$$

which have total mass $Z_t/Z_0$ and $\pi_t$ as a marginal, with proposals $K_t$ and incremental weights $\tilde w_t$. Theorem 2.3.1 of Naesseth, Lindsten and Schön, applied with $h_t(x_{0:t})=\varphi(x_t)$, then gives the identity. In the variant started from $\eta_0$, one more importance-sampling step, from $\eta_0$ to the target $\gamma_0/Z_0$, comes first.

## Sources

- C. A. Naesseth, F. Lindsten and T. B. Schön, *Elements of sequential Monte Carlo*, Foundations and Trends in Machine Learning 12(3) (2019), 187–306, <https://doi.org/10.1561/2200000074>; read in arXiv:1903.04797v3, numbering of v3, Sec. 2.3, Theorem 2.3.1 (unbiasedness of the sequential Monte Carlo approximation of integrals $\int h_t\,d\tilde\gamma_t$ against the unnormalized target, with proof referred to P. Del Moral, *Feynman–Kac formulae: genealogical and interacting particle systems with applications*, Springer (2004), Theorem 7.4.2), p. 32, for the sequential Monte Carlo method of its Algorithm 3.
- P. Del Moral, A. Doucet and A. Jasra, *Sequential Monte Carlo samplers*, J. R. Stat. Soc. B 68(3) (2006), 411–436, <https://doi.org/10.1111/j.1467-9868.2006.00553.x>; published version read from the authors' copy <https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf>, Sec. 3.1, pp. 416–417: the sampler is the standard sequential Monte Carlo method for the extended targets $\tilde\gamma_n(x_{1:n})=\gamma_n(x_n)\prod_{k=1}^{n-1}L_k(x_{k+1},x_k)$, which have $\pi_n$ as a marginal, with proposals $K_n$ and incremental weights (12).
