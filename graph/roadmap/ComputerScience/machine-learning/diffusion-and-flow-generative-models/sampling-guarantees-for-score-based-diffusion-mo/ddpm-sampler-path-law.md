# Continuous-time DDPM sampler path law

Let $d$ and $N$ be positive integers, let $h>0$, and set $T=Nh$. Let $q$ be a probability law on $\mathbb R^d$ with a smooth positive density, and let $q_u$ be its forward Ornstein–Uhlenbeck marginal at time $u\ge 0$. For each integer $j=1,\ldots,N$, let $s_{jh}:\mathbb R^d\to\mathbb R^d$ be a Borel function used as an estimate of the score of $q_{jh}$. Take $X_0$ with law $q_T$, independently of a standard $d$-dimensional Brownian motion $B$ starting at zero. The sampler path law $P_T^{q_T}$ is the distribution on $C([0,T];\mathbb R^d)$, with the Borel sigma algebra of the supremum norm, of the continuous process $X$ defined successively by

$$
X_t=X_{kh}+\int_{kh}^t \bigl(X_r+2s_{T-kh}(X_{kh})\bigr)\,dr+\sqrt{2}\,(B_t-B_{kh}),\qquad kh\le t\le(k+1)h,\quad k=0,\ldots,N-1.
$$

On each interval the score input is held at its value at the left endpoint.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)

## Proof depends on

None.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions, ICLR 2023 conference version, Section 2.1, equation (5), p. 5, and Appendix A, Notation, pp. 13–14. https://par.nsf.gov/servlets/purl/10502932
