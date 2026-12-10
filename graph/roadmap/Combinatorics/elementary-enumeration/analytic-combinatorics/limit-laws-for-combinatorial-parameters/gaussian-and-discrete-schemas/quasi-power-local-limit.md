# Uniform local normal approximation for quasi-powers

Take nonnegative integer-valued $X_n$ with PGFs $p_n$, given by the convergent series near $1$. On a fixed complex neighbourhood of $1$, suppose uniformly that

$$p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1})),$$

where $\beta_n,\kappa_n\to+\infty$, $A,B$ are holomorphic with $A(1)=B(1)=1$, and $v(B)>0$. Define the power using the local branch of $\log B$ that vanishes at $1$.

Use a fixed cutoff $0<\theta_0<\pi$. On $|t|\le\theta_0$, require $e^{it}$ to lie in the approximation and logarithm neighbourhood and require $\Re\log B(e^{it})\le -c t^2$ for some $c>0$. At the same cutoff require $|p_n(e^{it})|\le K^{-\beta_n}$ for $\theta_0\le|t|\le\pi$, for some $K>1$ and all large $n$. With the exact mean and standard deviation, the unit-lattice Gaussian local limit holds at rate $O(\beta_n^{-1/2}+\kappa_n^{-1})$.

## Expansion

Missing: a uniform Fourier inversion estimate for the matched inner and outer arcs, with the floor in the local-limit convention (Eq. (81) and Theorem IX.14, pp. 695–697).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Gaussian local convergence on the integer lattice](gaussian-unit-lattice-local-limit.md)

## Proof depends on

- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Sources

This is the matched-cutoff form of Theorem IX.14, not a claim for an arbitrary approximation neighbourhood; its complementary arc starts where the quadratic bound ends.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Theorem IX.14, Eqs. (82)–(83) and near-arc/far-arc proof, pp. 696–697; Definition IX.4, Eq. (81), p. 695; §VIII.8, central arc estimates in the proof of Theorem VIII.8, pp. 587–588](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), p. 588, central-arc formula used in the proof of Theorem VIII.8.
