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

Formalise the compact-uniform boundary-integral limit of Theorem IX.16(ii), using the first rescaled integrand of its proof (p. 710).

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Coefficient profiles for fractional singularities](fractional-singularity-coefficient-profiles.md)

## Proof depends on

- [Evaluation of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft-apply.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(ii), Eq. (104), printed p. 709, and the first rescaled integral in the case (ii) proof, printed p. 710; §IV.6.1, Lemma IV.1, pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf). The integrand is used on the upward imaginary axis rather than the printed rays.
- [Author errata, printed pp. 708–709, footnote and Eq. (102)](https://ac.cs.princeton.edu/errata). The coefficient estimate uses the integral profile also for zero and negative arguments.
