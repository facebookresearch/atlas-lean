# Paley–Wiener inversion is independent of the contour

Let $V$ be a finite-dimensional real normed vector space with Haar measure $dH$, and let $E$ be a finite-dimensional complex normed vector space. Equip the real dual $V^*$ with the dual norm and its complexification $V_{\mathbb C}^*$ with any norm. Write $d\xi$ for the measure on $V^*$ dual to $dH$ for the Fourier kernel $e^{-i\xi(H)}$.

An entire map $\Psi\colon V_{\mathbb C}^*\to E$ is of Paley–Wiener type if there is an $R\ge 0$ such that for every nonnegative integer $N$ there is a constant $C_N>0$ with

$$
\lVert\Psi(\lambda)\rVert \le C_N(1+\lVert\lambda\rVert)^{-N}e^{R\lVert\operatorname{Re}\lambda\rVert}
\qquad (\lambda\in V_{\mathbb C}^*).
$$

**Lemma** (implicit in Arthur, §12, p. 65, where the inverse integral is taken over any real translate of the imaginary dual). If $\Psi$ is of Paley–Wiener type, then for each $H\in V$ the integral

$$
\int_{V^*}\Psi(\Lambda+i\xi)e^{(\Lambda+i\xi)(H)}\,d\xi
$$

has the same value for every $\Lambda\in V^*$.

## Depends on

Its statement uses only the notions recalled above.

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md), for shifting the real part of the contour one coordinate at a time; rapid decay makes the integrals over the horizontal sides tend to zero.

## Sources

- J. Arthur, “An introduction to the trace formula,” in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, American Mathematical Society, 2005, pp. 1–263, <https://www.claymath.org/library/proceedings/cmip04c.pdf>, §12, p. 65, the inverse integral immediately before Lemma 12.2. Arthur uses a finite-dimensional space of cuspidal functions and writes the same inverse integral over $\Lambda+i\mathfrak{a}_P^*$ for any $\Lambda\in\mathfrak{a}_P^*$, so contour independence is implicit after factoring out the weight independent of the integration variable.
