# Centred window coefficients and the two-ray contour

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
- [Real part of a principal complex power with real exponent](real-part-of-a-principal-power.md): estimate the real part in the sectors between a ray and the imaginary axis.
- [Integrability of a power times a stretched exponential](integrable-power-times-a-stretched-exponential.md): control the tails of the absolute integrals.
- [Principal power of a product when the arguments add without wrapping](principal-power-of-a-product-without-argument-wrap.md): separate a positive dilation factor from a complex power.
- [Real-line integral under scalar dilation](real-line-integral-under-scalar-dilation.md): rescale the real parameter on the imaginary axis.

## Expansion

The missing step is the contour identification for the full real window. Obtain a settling source or a checked proof for the following target before making it a separate statement. For $1<\lambda<2$, $\beta>0$ and **every** real $y$, use the principal power and let $\mathcal L$ run inward along $1+r e^{-i\pi/\lambda}$ from $r=\infty$ to $r=0$, then outward along $1+r e^{i\pi/\lambda}$ from $r=0$ to $r=\infty$. Establish absolute convergence on this path and on the upward imaginary axis, then compare the integrals, with the goal

$$
\frac{1}{2\pi i}\int_{\mathcal L} e^{\beta t^\lambda-yt}\,dt
=\beta^{-1/\lambda} S_\lambda(\beta^{-1/\lambda}y).
$$

Control the outer connectors and the indentation at zero without crossing the principal cut. Keep the positive rescaling on the axis separate from the change of contour. For the coefficient formula use $\beta=c/a$ and $y=\mu x_{n,k}$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(ii), Eq. (104), printed p. 709, and the proof of case (ii), printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf). The proof prints a meeting point of $-1$ in the rescaled plane. It does not supply the comparison above for rays meeting at $+1$.
- [Errata for *Analytic Combinatorics*](https://ac.cs.princeton.edu/errata), entries for pp. 708–709 dated 6 March 2021, read 18 December 2026. For $1<\lambda<2$ the density formula in (102) is restricted to $x>0$. The profile here is the imaginary-axis integral.
- C. Banderier, P. Flajolet, G. Schaeffer and M. Soria, [*Random maps, coalescing saddles, singularity analysis, and Airy phenomena*](https://doi.org/10.1002/rsa.10021), Random Structures & Algorithms 19 (2001), 194–246, read in the [authors’ September 2001 version](https://lipn.fr/~cb/Papers/rsa.pdf), Theorem 11(ii), (66) and the proof of case (ii), pp. 37–38 of that file. This version also prints $-1$.
