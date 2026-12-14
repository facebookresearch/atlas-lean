# Uniform local normal approximation for quasi-powers

This node covers a uniform local limit law of the Gaussian type, with speed of convergence $O(\beta_n^{-1/2}+\kappa_n^{-1})$, for nonnegative integer-valued random variables $X_n$ whose probability generating functions $p_n$ satisfy a quasi-power approximation $p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1}))$ near $u=1$ under the conditions of the Quasi-powers Theorem, including the variability condition $v(B)\ne0$, together with a bound $|p_n(u)|\le K^{-\beta_n}$, $K>1$, on part of the unit circle. The source states it as Theorem IX.14, with the approximation uniform on a fixed complex neighbourhood $\Omega$ of $1$ and the bound on the part of the unit circle outside $\Omega$ (quoted under Remarks).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Gaussian local convergence on the integer lattice](gaussian-unit-lattice-local-limit.md)

## Proof depends on

- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Expansion

A good expansion has a statement of this local limit law from a source that settles it, and, for that statement, pages for the steps of the source's proof (pp. 696–697): the coefficient integral (83) over the unit circle, the central range $|\arg u|\le\theta_0$ treated as in the proof of Theorem VIII.8 (pp. 587–588), the remainder of the circle under the bound (82), and the tails from the large deviation estimate (Theorem IX.15).

## Remarks

The source's claims beyond the statement above. "Theorem IX.14 (Quasi-powers, Local Limit Law). Let $X_n$ be a sequence of non-negative discrete random variables with probability generating function $p_n(u)$. Assume that the $p_n(u)$ satisfy the conditions of the Quasi-powers Theorem, in particular, the quasi-power approximation, $p_n(u)=A(u)\cdot B(u)^{\beta_n}\bigl(1+O(\frac1{\kappa_n})\bigr)$, holds uniformly in a fixed complex neighbourhood $\Omega$ of 1. Assume in addition the existence of a uniform bound, (82) $|p_n(u)|\le K^{-\beta_n}$, for some $K>1$ and all $u$ in the intersection of the unit circle and the complement $\mathbb C\setminus\Omega$. Under these conditions, the distribution of $X_n$ satisfies a local limit law of the Gaussian type with speed of convergence $O(\beta_n^{-1/2}+\kappa_n^{-1})$." (§IX.9, p. 696.) Theorem IX.14 is not settled as printed; see issue #52436.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4 and Eq. (81), printed p. 695, and Theorem IX.14 with Eqs. (82)–(83) and its proof, printed pp. 696–697; §IX.5, Theorem IX.8, printed p. 645; §VIII.8, proof of Theorem VIII.8, printed pp. 587–588](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors' errata, printed p. 588](https://ac.cs.princeton.edu/errata): the central-arc integral in the proof of Theorem VIII.8.
