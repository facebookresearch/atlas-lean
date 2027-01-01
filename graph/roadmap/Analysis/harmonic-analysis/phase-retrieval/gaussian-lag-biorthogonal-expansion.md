# Biorthogonal recovery of a Gaussian lag product from vertical lines

Let $\beta,\sigma>0$, put $\alpha=\beta/2$ and $\varphi(t)=e^{-t^2/(2\sigma^2)}$, and let $f(t)=\sum_{k\in\mathbb Z}c_k\varphi(t-\beta k)$ pointwise with bounded complex coefficients. Fix $\omega\in\mathbb R$ and set $\varphi_\omega(t)=\varphi(t-\omega)\varphi(t)$. Let $H_\omega$ be the closed $L^2(\mathbb R)$ span of the Riesz basis $\{\varphi_\omega(\cdot-\alpha n):n\in\mathbb Z\}$ of translates. Write $d_\omega$ for the continuous real-valued representative of its canonical dual generator: the element of $H_\omega$ whose $L^2$ inner product with $\varphi_\omega(\cdot-\alpha n)$ is $1$ for $n=0$ and $0$ otherwise. With $V_\varphi f(y,\xi)=\int_{\mathbb R}f(s)\varphi(s-y)e^{-2\pi i s\xi}\,ds$, for every $x\in\mathbb R$ one has

$$
f(x+\omega)\overline{f(x)}=\sum_{n\in\mathbb Z}\left(\int_{\mathbb R}|V_\varphi f(\alpha n,\xi)|^2e^{2\pi i\omega\xi}\,d\xi\right)d_\omega(x+\omega-\alpha n).
$$

For fixed $\omega$ the series converges uniformly on compact intervals of $x$.

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Equivalence of Riesz bases and exact frames](../gabor-frames/riesz-basis-exact-frame-equivalence.md)

## Proof depends on

- [Gaussian lag products lie in the half-step shift-invariant space](gaussian-lag-product-half-step.md)
- [The frequency Fourier transform of a spectrogram is a lag correlation](spectrogram-frequency-lag-identity.md)

## Sources

- P. Grohs and L. Liehr, "Stable Gabor phase retrieval in Gaussian shift-invariant spaces via biorthogonality", Constructive Approximation 59 (2024), 61–111, doi:10.1007/s00365-023-09629-1, arXiv:2109.02494v4, Corollary 3.5, equation (20); Proposition 2.5 for convergence and Theorem 3.6 for the inverse-transform convention.
