# Factorial moments from a marked series

Let $H\in\mathbb Q[u][[t]]$ be the ordinary or exponential marked series of $(X,w)$ with scalar parameter $\xi:X\to\mathbb N$. Fix a nonempty size layer $X_n$ with the discrete σ-algebra and its uniform law. For $r\in\mathbb N$, write $(k)_{\underline r}=\prod_{i=0}^{r-1}(k-i)$, with factors taken as integers, the empty product equal to $1$, and value $0$ when $k<r$. With $P_n=[t^n]H$, the expectation in $\mathbb R$ is

$$\mathbb E_{X_n}\!\left[(\xi)_{\underline r}\right]=\frac{P_n^{(r)}(1)}{P_n(1)}.$$

Here $P_n^{(r)}$ is the $r$-fold polynomial derivative, evaluated at $1$ and read in $\mathbb R$; $P_n(1)>0$.

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential generating function of a marked class](exponential-marked-series.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Probability generating function at a fixed size](size-conditioned-pgf.md)
- [Expectation under the uniform distribution](../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-uniform-of-fintype.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Proposition III.2, Eq. (10) and following formula, pp. 158–159](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.iterate_derivative_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L131-L154) and [`Polynomial.iterate_derivative_X_pow_eq_C_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L531-L543).
