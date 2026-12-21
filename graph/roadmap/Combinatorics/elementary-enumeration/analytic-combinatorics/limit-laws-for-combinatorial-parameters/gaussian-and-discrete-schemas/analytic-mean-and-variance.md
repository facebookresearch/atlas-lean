# Logarithmic mean and variance coefficients

Take a complex function $f$ that is holomorphic at $1$ and satisfies $f(1)\ne0$. Its analytic mean and variance are

$$m(f)=\frac{f'(1)}{f(1)},\qquad v(f)=\frac{f''(1)+f'(1)}{f(1)}-\left(\frac{f'(1)}{f(1)}\right)^2.$$

Let $L(s)=\operatorname{Log}(f(e^s)/f(1))$ for complex $s$, where $\operatorname{Log}$ is the principal logarithm. Then $L(0)=0$, $L'(0)=m(f)$ and $L''(0)=v(f)$.

Let $X$ be a measurable random variable taking values in the nonnegative integers on a probability space $(\Omega,\mu)$. If the probability generating series $\sum_{n\ge 0}\mu(X=n)z^n$ converges to $f(z)$ for all complex $z$ in some neighbourhood of $1$, then $m(f)=\mathbb{E}_\mu[X]$ and $v(f)=\operatorname{Var}_\mu(X)$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Eq. (27) and following paragraph, p. 645; Note IX.21, p. 647](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [deriv_cgf_zero and iteratedDeriv_two_cgf_eq_integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/MGFAnalytic.lean).
