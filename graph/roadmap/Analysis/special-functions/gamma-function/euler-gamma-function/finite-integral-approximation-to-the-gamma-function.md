# Finite integral approximation to the gamma function

For $s\in\mathbb C$ with $\operatorname{Re}s>0$, Euler’s gamma integral is the limit of integrals over finite intervals:

$$
\lim_{n\to\infty}\int_0^n \left(1-\frac{x}{n}\right)^n x^{s-1}\,dx=\Gamma(s).
$$

The limit is through positive integers; for $x>0$ the power means $\exp((s-1)\log x)$ with the real logarithm.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=45), MAT 205A, revision of May 14, 2020, §14, Lemma 6, printed p. 42; the gamma integral is Theorem 31(4), p. 40.
- The mathlib Community, [pinned declaration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L273 "Complex.approx_Gamma_integral_tendsto_Gamma_integral").
