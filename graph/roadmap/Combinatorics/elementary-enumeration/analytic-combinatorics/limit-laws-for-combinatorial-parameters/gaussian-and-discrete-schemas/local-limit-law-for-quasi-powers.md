# Uniform local normal approximation for quasi-powers

Take nonnegative integer-valued $X_n$ with PGFs $p_n$, given by the convergent series near $1$. On a fixed complex neighbourhood of $1$, suppose uniformly that

$$p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1})),$$

where $\beta_n,\kappa_n\to+\infty$, $A,B$ are holomorphic with $A(1)=B(1)=1$, and $v(B)>0$. Define the power using the local branch of $\log B$ that vanishes at $1$.

Use a fixed cutoff $0<\theta_0<\pi$. On $|t|\le\theta_0$, require $e^{it}$ to lie in the approximation and logarithm neighbourhood and require $\Re\log B(e^{it})\le -c t^2$ for some $c>0$. At the same cutoff require $|p_n(e^{it})|\le K^{-\beta_n}$ for $\theta_0\le|t|\le\pi$, for some $K>1$ and all large $n$. With the exact mean and standard deviation, the unit-lattice Gaussian local limit holds at rate $O(\beta_n^{-1/2}+\kappa_n^{-1})$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Gaussian local convergence on the integer lattice](gaussian-unit-lattice-local-limit.md)

## Proof depends on

- [Uniform Fourier inversion on matched arcs for quasi-powers](uniform-fourier-inversion-on-matched-arcs.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Proof outline

This follows the proof of Theorem IX.14 (pp. 696–697). The [quasi-power moment estimates](quasi-power-moments.md) give the mean and variance of $X_n$, both asymptotically proportional to $\beta_n$, and the coefficients are $p_{n,k}=\frac1{2\pi}\int_{-\pi}^{\pi}p_n(e^{it})e^{-ikt}\,dt$ (83). The book's central range is the arc $|t|\le\beta_n^{-2/5}$, smaller than the fixed cutoff $\theta_0$ of the statement. There the quasi-power approximation gives the Gaussian local approximation for $k=\mu_n+x\sigma_n$ with $x$ in compact sets, as in the proof of Theorem VIII.8 (pp. 587–588); on the rest of the inner arc, $\beta_n^{-2/5}\le|t|\le\theta_0$, the bound $\Re\log B(e^{it})\le -ct^2$ makes the integrand small, and on the outer arc $\theta_0\le|t|\le\pi$ it is at most $K^{-\beta_n}$. The tails of the distribution and of the Gaussian density are small (for the distribution by the large deviation estimate, Theorem IX.15), so the approximation holds uniformly in real $x$, at rate $O(\beta_n^{-1/2}+\kappa_n^{-1})$. The [uniform Fourier inversion on matched arcs](uniform-fourier-inversion-on-matched-arcs.md) is this step.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Theorem IX.14, Eqs. (82)–(83) and its proof, printed pp. 696–697; Definition IX.4, Eq. (81), printed p. 695; §VIII.8, central-arc estimates in the proof of Theorem VIII.8, printed pp. 587–588](https://ac.cs.princeton.edu/home/AC.pdf).
  The page states Theorem IX.14 with the unit circle split at the fixed cutoff $\theta_0$: the approximation neighbourhood $\Omega$ contains the inner arc $|t|\le\theta_0$, (82) holds on the outer arc $\theta_0\le|t|\le\pi$, and the inner arc carries the further bound $\Re\log B(e^{it})\le -ct^2$, which Theorem IX.14 does not state and the proof's remainder estimate needs. The proof covers the central range as in the proof of Theorem VIII.8, the rest of the inner arc by that bound, and the outer arc by (82).
- [Authors' errata, printed p. 588](https://ac.cs.princeton.edu/errata): the central-arc integral in the proof of Theorem VIII.8.
