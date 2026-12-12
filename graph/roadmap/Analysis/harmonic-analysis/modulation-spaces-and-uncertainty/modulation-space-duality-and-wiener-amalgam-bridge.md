# Duality of modulation spaces and the Wiener amalgam bridge

For $1 \le p, q < \infty$, the topological dual of $M^{p,q}_m(\mathbb{R}^d)$ is canonically isomorphic to $M^{p',q'}_{1/m}(\mathbb{R}^d)$, yielding the Gelfand triple $S_0 \hookrightarrow L^2 \hookrightarrow S_0'$, while the Fourier transform identifies unweighted modulation spaces with Wiener amalgam spaces.

Let $d \ge 1$, let $1 \le p, q < \infty$ with Hölder conjugate exponents $p', q' \in (1, \infty]$ satisfying $1/p + 1/p' = 1$ and $1/q + 1/q' = 1$, and let $m$ be a $v$-moderate weight of polynomial growth.

1. **Duality.** The sesquilinear pairing $\langle f, h \rangle = \iint_{\mathbb{R}^{2d}} V_g f(x, \omega)\overline{V_g h(x, \omega)}\,dx\,d\omega$ (for a unit-norm window $g \in \mathcal{S}(\mathbb{R}^d)$) extends continuously from $\mathcal{S}(\mathbb{R}^d) \times \mathcal{S}(\mathbb{R}^d)$ to $M^{p,q}_m(\mathbb{R}^d) \times M^{p',q'}_{1/m}(\mathbb{R}^d)$ and induces a conjugate-linear topological isomorphism

$$
\bigl(M^{p,q}_m(\mathbb{R}^d)\bigr)^* \cong M^{p',q'}_{1/m}(\mathbb{R}^d)
$$

(equivalently a complex-linear isomorphism under the bilinear pairing $\langle f, h \rangle_{\mathrm{bilin}} = \iint V_g f(x, \omega) V_{\bar{g}} h(x, -\omega)\,dx\,d\omega$). In particular, the dual of Feichtinger's algebra $S_0(\mathbb{R}^d) = M^{1,1}(\mathbb{R}^d)$ is $S_0'(\mathbb{R}^d) = M^{\infty,\infty}(\mathbb{R}^d)$, giving the Banach–Gelfand triple $S_0(\mathbb{R}^d) \hookrightarrow L^2(\mathbb{R}^d) \hookrightarrow S_0'(\mathbb{R}^d)$.

2. **Fourier–amalgam identification.** Define the Fourier–Lebesgue Wiener amalgam space $W(\mathcal{F} L^p, L^q)(\mathbb{R}^d)$ to consist of all $h \in \mathcal{S}'(\mathbb{R}^d)$ for which the reversed mixed norm $\bigl(\int_{\mathbb{R}^d} (\int_{\mathbb{R}^d} |V_{\hat{g}} h(\omega, -x)|^p\,dx)^{q/p} d\omega\bigr)^{1/q}$ is finite (with essential suprema when $p = \infty$ or $q = \infty$). By the fundamental identity $V_g f(x, \omega) = e^{-2\pi i \langle x, \omega \rangle} V_{\hat{g}} \hat{f}(\omega, -x)$, the Fourier transform maps $M^{p,q}(\mathbb{R}^d)$ isomorphically onto $W(\mathcal{F} L^p, L^q)(\mathbb{R}^d)$ and satisfies $\mathcal{F}(M^{p,p}(\mathbb{R}^d)) = M^{p,p}(\mathbb{R}^d)$ for all $1 \le p \le \infty$.

## Depends on

- [Modulation spaces](modulation-spaces.md)
- [Window independence and Banach structure of modulation spaces](modulation-space-window-independence-and-banach-structure.md)
- [Feichtinger algebra](feichtinger-algebra.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Modulation spaces](modulation-spaces.md)
- [Window independence and Banach structure of modulation spaces](modulation-space-window-independence-and-banach-structure.md)
- [STFT inversion formula and reproducing-kernel range](../time-frequency-representations/stft-inversion-and-reproducing-kernel.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 11, §11.3, Theorem 11.3.6, and Chapter 12, §12.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
