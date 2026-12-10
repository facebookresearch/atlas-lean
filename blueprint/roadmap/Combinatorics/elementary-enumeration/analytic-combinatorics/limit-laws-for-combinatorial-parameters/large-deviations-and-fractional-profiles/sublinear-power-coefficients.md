# Coefficients in a sublinear power window

Let $H(z)=\sum_{j\ge0}h_jz^j$ have nonnegative real coefficients, support of largest span one, finite positive radius of convergence $\rho$, and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-cZ^\lambda+O(Z),\qquad 0<\lambda<1,\quad \sigma>0,\quad c>0.
$$

For positive integers $n,k$, put $x_{n,k}=k/n^\lambda$. For each compact interval $K\subset(0,\infty)$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{n}\left(S_\lambda\!\left(\frac{c}{\sigma}x_{n,k}\right)+o(1)\right).
$$

## Expansion

Formalise the compact-uniform boundary-integral limit of Theorem IX.16(i), using the rescaled integrand before Eq. (106) (p. 710).

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Coefficient profiles for fractional singularities](fractional-singularity-coefficient-profiles.md)

## Proof depends on

- [Evaluation of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft-apply.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(i), Eqs. (102) first branch and (103), printed p. 709, and the rescaled integral before Eq. (106), printed p. 710; §IV.6.1, Lemma IV.1, pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf). The normalisation follows the upward integral, not the printed series in Eq. (106).
