# Coefficients in a centred fractional-power window

Let $H(z)=\sum_{j\ge0}h_jz^j$ have nonnegative real coefficients, support of largest span one, finite positive radius of convergence $\rho$, and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-aZ+cZ^\lambda+O(Z^2),\qquad 1<\lambda<2,\quad \sigma>0,\quad a>0,\quad c>0.
$$

Put $\mu=a/\sigma$ and $b=(c/a)^{1/\lambda}$. For positive integers $n,k$, set $x_{n,k}=(k-n/\mu)/n^{1/\lambda}$. For each compact interval $K\subset\mathbb R$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{b n^{1/\lambda}}\left(S_\lambda\!\left(\frac{\mu x_{n,k}}{b}\right)+o(1)\right).
$$

## Expansion

- A good expansion has a page for the identity $\frac{1}{2\pi i}\int_{\mathcal L}\exp(\beta t^\lambda-yt)\,dt=\beta^{-1/\lambda}S_\lambda(\beta^{-1/\lambda}y)$ for $\beta>0$ and real $y$, between the integral over the two-ray path of [Two-ray contour approximation for coefficients of centred semi-large powers](two-ray-approximation-for-centred-semi-large-powers.md) and the [coefficient profile](fractional-singularity-coefficient-profiles.md), from a source that settles it; the theorem then follows from that lemma with $\beta=c/a$ and $y=\mu x_{n,k}$.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Coefficient profiles for fractional singularities](fractional-singularity-coefficient-profiles.md)

## Proof depends on

- [Two-ray contour approximation for coefficients of centred semi-large powers](two-ray-approximation-for-centred-semi-large-powers.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(ii), Eq. (104), printed p. 709, and the proof of case (ii), printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf).
