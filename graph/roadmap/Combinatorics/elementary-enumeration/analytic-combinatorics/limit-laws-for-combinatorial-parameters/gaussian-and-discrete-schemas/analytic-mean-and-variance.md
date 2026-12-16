# Logarithmic mean and variance coefficients

Take a complex function $f$ that is holomorphic at $1$ and satisfies $f(1)\ne0$. Its analytic mean and variance are

$$m(f)=\frac{f'(1)}{f(1)},\qquad v(f)=\frac{f''(1)+f'(1)}{f(1)}-\left(\frac{f'(1)}{f(1)}\right)^2.$$

In the variable $s$ these are the first and second derivatives at $0$ of $\log(f(e^s)/f(1))$, with the local logarithm chosen to vanish there. If $f$ is the convergent PGF of a nonnegative integer-valued random variable near $1$, the two numbers are its expectation and variance, respectively.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [Series form of the probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf-eq-tsum.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Eq. (27) and following paragraph, p. 645; Note IX.21, p. 647](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [deriv_cgf_zero and iteratedDeriv_two_cgf_eq_integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/MGFAnalytic.lean).
