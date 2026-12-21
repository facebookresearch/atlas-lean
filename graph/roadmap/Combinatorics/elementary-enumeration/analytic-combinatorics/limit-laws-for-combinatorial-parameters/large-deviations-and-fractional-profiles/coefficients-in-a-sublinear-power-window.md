# Coefficients in a sublinear power window

Let $H(z)=\sum_{j\ge0}h_jz^j$ have finite positive radius of convergence $\rho$ and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-cZ^\lambda+O(Z),\qquad 0<\lambda<1,\quad \sigma>0,\quad c>0.
$$

For positive integers $n,k$, put $x_{n,k}=k/n^\lambda$. For each compact interval $K\subset(0,\infty)$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{n}\left(S_\lambda\!\left(\frac{c}{\sigma}x_{n,k}\right)+o(1)\right).
$$

## Expansion

- A good expansion has a page for the identity $\frac{1}{2\pi i}\int_{\mathcal H}\exp(t-yt^\lambda)\,dt=S_\lambda(y)$ for $y>0$, between the integral over the Hankel path of [Hankel-contour approximation for coefficients of semi-large powers](hankel-approximation-for-semi-large-powers.md) and the [coefficient profile](fractional-singularity-coefficient-profiles.md), from a source that settles it; the theorem then follows from that lemma.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Coefficient profiles for fractional singularities](fractional-singularity-coefficient-profiles.md)

## Proof depends on

- [Hankel-contour approximation for coefficients of semi-large powers](hankel-approximation-for-semi-large-powers.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(i), Eq. (103), printed p. 709, and the proof of case (i), printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf).
