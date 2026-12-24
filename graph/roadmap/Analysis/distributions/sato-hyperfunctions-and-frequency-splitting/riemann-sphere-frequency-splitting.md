# Frequency splitting on the Riemann sphere

Rudin (Chapter 17 (not read; unverified)) and Penrose (§9.3 (not read; unverified)) state that on the unit circle $\mathbb{T}=\{\zeta\in\mathbb{C}:|\zeta|=1\}$, $L^2(\mathbb{T})$ splits orthogonally into its non-negative-frequency and negative-frequency parts. These are exactly the $L^2$ boundary values of Hardy-class holomorphic functions on the inner disc and on the outer hemisphere vanishing at $\infty$.

Give $\mathbb{T}$ the normalized arc-length measure $dm=d\theta/2\pi$ (for $\zeta=e^{i\theta}$). For $f\in L^2(\mathbb{T})$ and $n\in\mathbb{Z}$ let

$$
c_n(f)=\int_{\mathbb{T}}f(\zeta)\,\zeta^{-n}\,dm(\zeta)=\frac{1}{2\pi}\int_0^{2\pi}f(e^{i\theta})e^{-in\theta}\,d\theta,
$$

and let $L^2_+=\{f:c_n(f)=0\text{ for all }n<0\}$ and $L^2_-=\{f:c_n(f)=0\text{ for all }n\ge0\}$. Let $\mathbb{D}=\{|z|<1\}$ and $\mathbb{D}^*=\{z\in\mathbb{C}:|z|>1\}$. Define

$$
H^2_+=\Bigl\{F\text{ holomorphic on }\mathbb{D}:\ \|F\|^2=\sup_{0<r<1}\int_{\mathbb{T}}|F(r\zeta)|^2\,dm(\zeta)<\infty\Bigr\},
$$

and let $H^2_-$ be the set of holomorphic $G$ on $\mathbb{D}^*$ such that $w\mapsto G(1/w)$ extends holomorphically to $w=0$ with value $0$ (so $G(\infty)=0$ on the Riemann sphere) and $\|G\|^2=\sup_{r>1}\int_{\mathbb{T}}|G(r\zeta)|^2\,dm(\zeta)<\infty$. Then:

1. $L^2_+$ and $L^2_-$ are closed, mutually orthogonal subspaces of $L^2(\mathbb{T})$ with $L^2(\mathbb{T})=L^2_+\oplus L^2_-$; every $f$ decomposes uniquely as $f=f_++f_-$ with $f_\pm\in L^2_\pm$, and $\|f\|_2^2=\|f_+\|_2^2+\|f_-\|_2^2$.
2. For $f\in L^2_+$ the series $F(z)=\sum_{n\ge0}c_n(f)z^n$ converges on $\mathbb{D}$, $F\in H^2_+$, $\|F\|=\|f\|_2$, and $\zeta\mapsto F(r\zeta)$ converges to $f$ in $L^2(\mathbb{T})$ as $r\to1^-$. Every $F\in H^2_+$ arises in this way from exactly one $f\in L^2_+$.
3. For $f\in L^2_-$ the series $G(z)=\sum_{n\le-1}c_n(f)z^n$ converges on $\mathbb{D}^*$, $G\in H^2_-$, $\|G\|=\|f\|_2$, and $\zeta\mapsto G(r\zeta)$ converges to $f$ in $L^2(\mathbb{T})$ as $r\to1^+$. Every $G\in H^2_-$ arises in this way from exactly one $f\in L^2_-$.

For general $f\in L^2(\mathbb{T})$, both pieces come from one Cauchy integral: with

$$
\Phi(z)=\frac{1}{2\pi i}\oint_{\mathbb{T}}\frac{f(\zeta)}{\zeta-z}\,d\zeta=\int_{\mathbb{T}}\frac{\zeta f(\zeta)}{\zeta-z}\,dm(\zeta)\qquad(|z|\ne1),
$$

the holomorphic functions attached to $f_+$ and $f_-$ are $\Phi$ on $\mathbb{D}$ and $-\Phi$ on $\mathbb{D}^*$.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Related topics

- [Hardy space](../../complex-analysis/analytic-function-spaces/hardy-space/README.md) — the Hardy-space pages of the disc.
- [The boundary Hardy space H¹](../../complex-analysis/analytic-function-spaces/hardy-space/h1.md) — the $L^1$ analogue of $L^2_+$, defined by the vanishing of negative Fourier coefficients.
- [Fatou's theorem on radial limits](../../complex-analysis/analytic-function-spaces/fatou-radial-limit.md) — almost-everywhere radial limits of bounded holomorphic functions on the disc.
- [Automorphisms of the Riemann sphere are Möbius transformations](../../complex-analysis/riemann-sphere-and-multivalued-logarithm/riemann-sphere-automorphisms-mobius.md)

## Sources

- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 17 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.3 (not read; unverified).
