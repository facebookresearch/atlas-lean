# Quantitative normal convergence for quasi-powers

Let the real variables $X_n$ have moment generating functions $M_n$ finite on $(-r,r)$ for a common $r>0$ and holomorphic on $|s|<r$. Suppose uniformly on that disk that

$$M_n(s)=e^{\beta_n U(s)+V(s)}(1+O(\kappa_n^{-1})),$$

where $U,V$ are holomorphic on $|s|\le r$, $\beta_n,\kappa_n\to+\infty$, and $U''(0)>0$. Then for the standard normal CDF $\Phi$,

$$\mathbb P\!\left(\frac{X_n-\beta_n U'(0)}{\sqrt{\beta_n U''(0)}}\le x\right)=\Phi(x)+O(\kappa_n^{-1}+\beta_n^{-1/2})$$

uniformly for $x\in\mathbb R$. The error has the same order when using the exact mean and positive standard deviation.

For a nonnegative integer-valued law one may use the uniform approximation $p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1}))$ for its convergent PGF series on a fixed complex neighbourhood of $1$. In this formulation $A,B$ are holomorphic there with $A(1)=B(1)=1$ and $v(B)>0$, and $\log B$ is chosen to be zero at $1$. The leading centre and scale are then $\beta_n m(B)$ and $\sqrt{\beta_n v(B)}$.

## Expansion

Missing: the small-frequency error bound for the smoothing integral and the uniform comparison with exact standardisation (Lemma IX.1 and Note IX.22, pp. 646–647).

## Depends on

- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [A characteristic-function bound for distribution functions](characteristic-function-bound-for-distribution-functions.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Has Deriv At std Normal cdf](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Theorem IX.8, Eqs. (28)–(30), pp. 645–646; Lemma IX.1, Eqs. (31)–(33) and proof, pp. 646–647; Note IX.22, p. 647](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [ProbabilityTheory.charFun_gaussianReal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean).
