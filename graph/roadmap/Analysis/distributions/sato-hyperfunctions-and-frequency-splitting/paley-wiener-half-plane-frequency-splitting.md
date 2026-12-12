# Paley–Wiener theorem for positive-frequency functions on the line

A function $f\in L^2(\mathbb{R})$ has Fourier transform vanishing almost everywhere on $(-\infty,0)$ if and only if $f$ is the $L^2$ boundary value, from above, of a holomorphic function $F$ in the Hardy space $H^2(\mathbb{C}_+)$ of the upper half-plane $\mathbb{C}_+=\{z\in\mathbb{C}:\operatorname{Im}z>0\}$; then $F$ is unique.

Use the unitary Fourier transform on $L^2(\mathbb{R})$: $\hat f=(2\pi)^{-1/2}\mathcal{F}f$, where $\mathcal{F}$ is the $L^2$ extension of $\int_{\mathbb{R}}f(t)e^{-i\omega t}\,dt$, so that $\|\hat f\|_2=\|f\|_2$ and, for $f\in L^1(\mathbb{R})\cap L^2(\mathbb{R})$,

$$
\hat f(\omega)=\frac{1}{\sqrt{2\pi}}\int_{\mathbb{R}}f(t)\,e^{-i\omega t}\,dt .
$$

Let $H^2(\mathbb{C}_+)$ be the space of holomorphic $F$ on $\mathbb{C}_+$ with

$$
\|F\|^2=\sup_{y>0}\int_{\mathbb{R}}|F(x+iy)|^2\,dx<\infty .
$$

For $f\in L^2(\mathbb{R})$ the following are equivalent:

1. $\hat f(\omega)=0$ for almost every $\omega<0$;
2. there is $F\in H^2(\mathbb{C}_+)$ such that $x\mapsto F(x+iy)$ converges to $f$ in $L^2(\mathbb{R})$ as $y\to0^+$.

When they hold, $F$ in (2) is unique and is given, for every $z\in\mathbb{C}_+$, by the absolutely convergent integral

$$
F(z)=\frac{1}{\sqrt{2\pi}}\int_0^\infty\hat f(\omega)\,e^{i\omega z}\,d\omega ;
$$

moreover $\int_{\mathbb{R}}|F(x+iy)|^2\,dx=\int_0^\infty|\hat f(\omega)|^2e^{-2\omega y}\,d\omega$ for $y>0$, so $\|F\|^2=\|f\|_2^2$. Every $F\in H^2(\mathbb{C}_+)$ arises in this way from exactly one such $f$, so $f\mapsto F$ is an isometric isomorphism from $\{f\in L^2(\mathbb{R}):\hat f=0\text{ a.e. on }(-\infty,0)\}$ onto $H^2(\mathbb{C}_+)$.

## Depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Related topics

- [Frequency splitting on the Riemann sphere](riemann-sphere-frequency-splitting.md) — the analogue on the unit circle.
- [Paley–Wiener–Schwartz theorem](../oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md) — Fourier–Laplace transforms of compactly supported distributions.

## Sources

- Raymond E. A. C. Paley and Norbert Wiener, *Fourier Transforms in the Complex Domain*, American Mathematical Society Colloquium Publications 19, American Mathematical Society, 1934.
- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 19 (holomorphic Fourier transforms), Theorem 19.2.
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.5.
