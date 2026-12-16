# Uniform Fourier inversion on matched arcs for quasi-powers

This node covers the inversion step in the proof of the uniform local normal approximation for quasi-powers. Take nonnegative integer-valued $X_n$ whose probability generating functions satisfy $p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1}))$ uniformly near $1$, with $v(B)>0$, the bound $\Re\log B(e^{it})\le -ct^2$ on the inner arc $|t|\le\theta_0$ and the bound $|p_n(e^{it})|\le K^{-\beta_n}$ on the outer arc $\theta_0\le|t|\le\pi$. The step estimates the coefficients $p_{n,k}=\frac1{2\pi}\int_{-\pi}^{\pi}p_n(e^{it})e^{-ikt}\,dt$ uniformly in $k$ by splitting the integral at $\theta_0$ and comparing the inner integral with the Gaussian density, with the floor of the local-limit convention. Flajolet and Sedgewick's proof of Theorem IX.14 does the corresponding step with the central range $|t|\le\beta_n^{-2/5}$, through the treatment of large powers in the proof of Theorem VIII.8, the bound (82) and the tails from Theorem IX.15; in the matched form the bound $\Re\log B(e^{it})\le -ct^2$ handles the rest of the inner arc, $\beta_n^{-2/5}\le|t|\le\theta_0$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Gaussian local convergence on the integer lattice](gaussian-unit-lattice-local-limit.md)

## Proof depends on

- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Expansion

A good expansion states the inversion estimate precisely, with its rate and the floor of the local-limit convention (81), and adds pages for the comparison of the inner integral with the Gaussian integral, the bound on the outer arc, and the tail estimates that extend the approximation from compact ranges of $x$ to all real $x$ (Eq. (81) and Theorem IX.14, pp. 695–697).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4, Eq. (81), printed p. 695, and the proof of Theorem IX.14, Eq. (83), printed pp. 696–697; §VIII.8, central-arc estimates in the proof of Theorem VIII.8, printed pp. 587–588](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors' errata, printed p. 588](https://ac.cs.princeton.edu/errata): the central-arc integral in the proof of Theorem VIII.8.
