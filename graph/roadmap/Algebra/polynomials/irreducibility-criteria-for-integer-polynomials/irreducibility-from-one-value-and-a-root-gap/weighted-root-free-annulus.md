# Weighted coefficient bounds give a root-free annulus

Let $n\ge 2$ be an integer and let $P(z)=\sum_{k=0}^n a_k z^{d_k}$, where $a_0,\ldots,a_n$ are nonzero complex numbers and $0=d_0<d_1<\cdots<d_n$ are integer exponents. Fix $j\in\{1,\ldots,n-1\}$ and positive real weights $\mu_k$ for $0\le k\le n$, $k\ne j$, such that $\sum_{k\ne j}\mu_k\le 1$.

Let $A$ and $B$ be positive real numbers with $A<B$. Suppose that

$$|a_k|A^{d_k-d_j}\le \mu_k|a_j|\quad(0\le k<j),\qquad |a_k|B^{d_k-d_j}\le \mu_k|a_j|\quad(j<k\le n).$$

Then $P(z)\ne 0$ for every $z\in\mathbb C$ with $A<|z|<B$. The conclusion does not exclude roots on the boundary circles.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- Monotonicity of positive and negative integer powers on the positive real axis.
- Multiplicativity of complex modulus and the triangle inequality for finite sums.

## Proof

Put $t=|z|$ for a point in the annulus. For $k<j$ the exponent $d_k-d_j$ is negative, so $t^{d_k-d_j}<A^{d_k-d_j}$. For $k>j$ it is positive, so $t^{d_k-d_j}<B^{d_k-d_j}$. In either case $|a_k|t^{d_k}<\mu_k|a_j|t^{d_j}$. Summing over the other terms and using the bound on the sum of the weights gives

$$\sum_{k\ne j}|a_k|t^{d_k}<|a_j|t^{d_j}.$$

The triangle inequality now prevents the other terms from canceling $a_jz^{d_j}$.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Section 2, proof of Theorem 1.2, pp. 515–516, especially inequality (2). The boundary inequalities above express the same termwise bounds without fractional powers.
