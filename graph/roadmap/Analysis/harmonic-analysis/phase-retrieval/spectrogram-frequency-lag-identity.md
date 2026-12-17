# The frequency Fourier transform of a spectrogram is a lag correlation

Let $f\in L^\infty(\mathbb R)$ and $g\in L^2(\mathbb R)$ be complex-valued. For $x\in\mathbb R$, define $V_gf(x,\cdot)$ as the $L^2$ Fourier transform of $s\mapsto f(s)\overline{g(s-x)}$, with the convention $\widehat u(\xi)=\int_{\mathbb R}u(s)e^{-2\pi i s\xi}\,ds$ for $u\in L^1\cap L^2$. For any $\omega\in\mathbb R$ write $u_\omega(s)=u(s-\omega)\overline{u(s)}$. Then for every $x,\omega\in\mathbb R$,

$$
\int_{\mathbb R}|V_gf(x,\xi)|^2e^{-2\pi i\omega\xi}\,d\xi
=\int_{\mathbb R}f_\omega(s)\overline{g_\omega(s-x)}\,ds.
$$

Both integrals are absolutely convergent.

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Proof depends on

- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md)

## Sources

- P. Grohs and L. Liehr, "Stable Gabor phase retrieval in Gaussian shift-invariant spaces via biorthogonality", Constructive Approximation 59 (2024), 61–111, doi:10.1007/s00365-023-09629-1, arXiv:2109.02494v4, Proposition 3.4.
