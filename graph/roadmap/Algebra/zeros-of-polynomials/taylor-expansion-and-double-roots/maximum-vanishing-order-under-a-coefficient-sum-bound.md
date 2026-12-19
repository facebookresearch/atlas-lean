# Maximum vanishing order under a coefficient sum bound

**Definition (Erdélyi, §1, v1, p. 2, $p=1$).** For a positive integer $n$ and a real number $L>0$, let $\kappa_1(n,L)$ be the largest nonnegative integer $k$ for which there is a nonzero complex polynomial $P(x)=\sum_{j=0}^n a_jx^j$ such that $(x-1)^k\mid P(x)$ and

$$
|a_0|\ge L\sum_{j=1}^n |a_j|.
$$

Here $|\cdot|$ is the complex modulus. The sum on the right omits the constant coefficient.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficient representation.
- [L1 norm as a sum over the support](../l1-norm-and-root-bounds-for-polynomials/l1-norm-def.md) gives the coefficient sum for the polynomial $P-a_0$.

## Sources

- Tamás Erdélyi, [*Coppersmith–Rivlin type inequalities and the order of vanishing of polynomials at 1*](https://doi.org/10.4064/aa8129-11-2015), *Acta Arithmetica* **172** (2016), no. 3, 271–284. [arXiv:1406.2560v1](https://arxiv.org/abs/1406.2560v1), §1, p. 2, definition of $\kappa_p(n,L)$ specialized to $p=1$.
