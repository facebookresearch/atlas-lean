# Local Gabor stability at a single nonzero anchor

Let $\beta,\sigma>0$, $\alpha=\beta/2$, and $\varphi(t)=e^{-t^2/(2\sigma^2)}$. Let $f$ and $g$ each be a pointwise sum of translates $\varphi(\cdot-\beta k)$, $k\in\mathbb Z$, with its own bounded complex coefficient sequence. For $p\in\mathbb R$ and $r>0$ suppose $f(p)$ and $g(p)$ are both nonzero. Set $I=[p-r,p+r]$ and let $\tau$ be the unique complex number of modulus one for which $\tau g(p)/f(p)$ is positive real. Define

$$
\Delta=\sup_{n\in\mathbb Z}\int_{\mathbb R}\left|\,|V_\varphi f(\alpha n,\xi)|^2-|V_\varphi g(\alpha n,\xi)|^2\,\right|\,d\xi,
\qquad V_\varphi u(y,\xi)=\int_{\mathbb R}u(s)\varphi(s-y)e^{-2\pi i s\xi}\,ds.
$$

Let $d_0$ be the continuous canonical dual generator of the translates $\varphi^2(\cdot-\alpha n)$: it belongs to their closed $L^2$ span and its inner product with the translate indexed by $n$ is $1$ if $n=0$ and $0$ otherwise. Write $D_0=\sup_{t\in\mathbb R}\sum_{n\in\mathbb Z}|d_0(t-\alpha n)|$ for the finite sum bound. With $\|\cdot\|_{L^\infty(I)}$ denoting the supremum on $I$ for these continuous functions, one has

$$
\|f-\tau g\|_{L^\infty(I)}\le \frac{D_0\Delta}{|g(p)|}\left(e^{r^2/(4\sigma^2)}+\frac{\|f\|_{L^\infty(I)}}{|f(p)|+|g(p)|}\right).
$$

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Equivalence of Riesz bases and exact frames](../gabor-frames/riesz-basis-exact-frame-equivalence.md)

## Proof depends on

- [Biorthogonal recovery of a Gaussian lag product from vertical lines](gaussian-lag-biorthogonal-expansion.md)

## Sources

- P. Grohs and L. Liehr, "Stable Gabor phase retrieval in Gaussian shift-invariant spaces via biorthogonality", Constructive Approximation 59 (2024), 61–111, doi:10.1007/s00365-023-09629-1, arXiv:2109.02494v4, Lemma 3.8 and equation (25), with the dual translate sum normalized at lag zero.
