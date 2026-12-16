# Normal convergence with a varying analytic exponent

Let $X_n$ take values in $\mathbb Z_{\ge0}$ and have PGFs $p_n$ converging as power series on a fixed complex neighbourhood $U$ of $1$. Suppose $p_n(u)=\exp(h_n(u))(1+o(1))$ uniformly on $U$, with $h_n$ holomorphic there. Set $a_n=h_n'(1)$ and $s_n^2=h_n'(1)+h_n''(1)$, taking real centring and scale. Require $s_n^2\to+\infty$ and

$$\sup_{u\in U}|h_n^{(3)}(u)|/s_n^3\longrightarrow 0,$$

where $s_n$ is the positive square root for large $n$. Then $(X_n-a_n)/s_n$ tends in law to the standard normal; its CDF converges uniformly on $\mathbb R$.

## Expansion

Missing: a log-coordinate Taylor bound under (77)–(78) and the upgrade from weak to uniform CDF convergence for a continuous limit (pp. 690 and 639).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Convergence in distribution through bounded continuous functions](../../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Continuous cdf gaussian Real](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/continuous-cdf-gaussian-real.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.8, Theorem IX.13 and Eqs. (77)–(78), p. 690; §IX.4.1, discussion following Definition IX.3, p. 639; Note IX.45 on the distinct rate question, p. 691](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [tilted variance as iteratedDeriv_two_cgf_eq_integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/MGFAnalytic.lean).
- Pinned Mathlib implementation inputs: [tendstoInDistribution_iff_tendsto_charFun](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/LevyConvergence.lean).
