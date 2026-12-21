# Coefficients in a centred fractional-power window

Let $H(z)=\sum_{j\ge0}h_jz^j$ have nonnegative real coefficients, support of largest span one, finite positive radius of convergence $\rho$, and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-aZ+cZ^\lambda+O(Z^2),\qquad 1<\lambda<2,\quad \sigma>0,\quad a>0,\quad c>0.
$$

Put $\mu=a/\sigma$ and $b=(c/a)^{1/\lambda}$. For positive integers $n,k$, set $x_{n,k}=(k-n/\mu)/n^{1/\lambda}$. For each compact interval $K\subset\mathbb R$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{b n^{1/\lambda}}\left(S_\lambda\!\left(\frac{\mu x_{n,k}}{b}\right)+o(1)\right).
$$

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Coefficient profiles for fractional singularities](fractional-singularity-coefficient-profiles.md)

## Proof depends on

- [Two-ray contour approximation for coefficients of centred semi-large powers](two-ray-approximation-for-centred-semi-large-powers.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Real part of a principal complex power with real exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/real-part-of-a-principal-power.md)
- [Integrability of a power times a stretched exponential](../../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-power-times-a-stretched-exponential.md)
- [Principal power of a product when the arguments add without wrapping](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/principal-power-of-a-product-without-argument-wrap.md)
- [Real-line integral under scalar dilation](../../../../../MeasureTheory/haar-measure/real-line-integral-under-scalar-dilation.md)

## Expansion

For $1<\lambda<2$, $\beta>0$ and every real $y$, let $\mathcal L$ run from infinity to $1$ along $1+r e^{-i\pi/\lambda}$ and from $1$ to infinity along $1+r e^{i\pi/\lambda}$, with $r\ge 0$. The power $t^\lambda$ is principal. The remaining targets are:

- Absolute convergence of the integrals of $e^{\beta t^\lambda-yt}$ on $\mathcal L$ and on the upward imaginary axis.
- Equality of the two contour integrals.
- The positive scaling identity for the imaginary-axis integral and the resulting profile formula

$$
\frac{1}{2\pi i}\int_{\mathcal L} e^{\beta t^\lambda-yt}\,dt
=\beta^{-1/\lambda} S_\lambda(\beta^{-1/\lambda}y).
$$

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(ii), Eq. (104), printed p. 709, and the proof of case (ii), printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf). The proof prints a meeting point of $-1$ in the rescaled plane. It does not supply the comparison above for rays meeting at $+1$.
- [Errata for *Analytic Combinatorics*](https://ac.cs.princeton.edu/errata), entries for pp. 708–709 dated 6 March 2021, read 18 December 2026. For $1<\lambda<2$ the density formula in (102) is restricted to $x>0$. The profile here is the imaginary-axis integral.
- C. Banderier, P. Flajolet, G. Schaeffer and M. Soria, [*Random maps, coalescing saddles, singularity analysis, and Airy phenomena*](https://doi.org/10.1002/rsa.10021), Random Structures & Algorithms 19 (2001), 194–246, read in the [authors’ September 2001 version](https://lipn.fr/~cb/Papers/rsa.pdf), Theorem 11(ii), (66) and the proof of case (ii), pp. 37–38 of that file. This version also prints $-1$.
