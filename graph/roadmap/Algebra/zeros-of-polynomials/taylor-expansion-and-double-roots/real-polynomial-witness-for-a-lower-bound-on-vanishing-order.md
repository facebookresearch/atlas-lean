# Real polynomial witness for a lower bound on vanishing order

**Lemma (Erdélyi, Lemma 3.4, v1, §3, p. 4).** Let $n$ be a positive integer and $0<L<1$. There exists a nonzero polynomial $P(x)=\sum_{j=0}^n a_jx^j$ with real coefficients satisfying

$$
a_0\ge L\sum_{j=1}^n |a_j|
$$

whose order of vanishing at $1$ is at least $\frac{1}{5}\sqrt{(n-1)(1-L)}$. The order is the largest integer $k\ge 0$ for which $(x-1)^k$ divides $P(x)$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the real polynomial setting.
- [L1 norm as a sum over the support](../l1-norm-and-root-bounds-for-polynomials/l1-norm-def.md) gives the sum of the absolute values of the nonconstant coefficients.

## Sources

- Tamás Erdélyi, [*Coppersmith–Rivlin type inequalities and the order of vanishing of polynomials at 1*](https://doi.org/10.4064/aa8129-11-2015), *Acta Arithmetica* **172** (2016), no. 3, 271–284. [arXiv:1406.2560v1](https://arxiv.org/abs/1406.2560v1), §3, Lemma 3.4, p. 4; proof in §4, pp. 8–9.
