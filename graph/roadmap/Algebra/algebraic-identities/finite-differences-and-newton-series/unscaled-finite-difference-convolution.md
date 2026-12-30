# Unscaled finite-difference convolution

Fix a real step $b>0$ and a nonnegative integer $n$. For $p,r\in\mathbb R[x]$, each either zero or of degree at most $n$, define their unscaled finite-difference convolution by

$$
C_{b,n}(p,r)(x)=\sum_{k=0}^{n}(\Delta_b^k p)(x)\,(\Delta_b^{n-k}r)(0).
$$

Here $\Delta_b$ is the scaled backward difference with step $b$. Only the differenced second input is evaluated at zero, and the sum is not divided by $n!$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Scaled backward difference of a polynomial](scaled-backward-difference.md)

## Proof depends on

None.

## Sources

- Jonathan Leake and Nick Ryder, *Connecting the $q$-multiplicative convolution and the finite difference convolution*, Advances in Mathematics 374 (2020), article 107334, doi:10.1016/j.aim.2020.107334; arXiv:1712.02499v1, Section 1, “The $b$-Additive Convolution,” p. 2.
