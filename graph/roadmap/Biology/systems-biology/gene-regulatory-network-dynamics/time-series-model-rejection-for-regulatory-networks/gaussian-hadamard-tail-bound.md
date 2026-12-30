# Gaussian tail bound for the operator norm of a Hadamard product

Let $m,n$ be nonnegative integers with $m+n\ge 1$, and fix $C\in\mathbb R^{m\times n}$. Give $\mathbb R^{mn}$ the product of $mn$ standard normal laws. Arrange its coordinates into an $m\times n$ matrix $Z$, so the entries are independent with law $N(0,1)$. The Hadamard product $C\circ Z$ has entries $C_{ij}Z_{ij}$.

Let $\sigma^2$ be the largest squared Euclidean norm among all rows and columns of $C$:

$$
\sigma^2=\max\left(\left\{\sum_{j=1}^n C_{ij}^2:1\le i\le m\right\}
\cup\left\{\sum_{i=1}^m C_{ij}^2:1\le j\le n\right\}\right).
$$

For every real $x\ge 0$, the Euclidean operator norm satisfies

$$
\Pr\bigl(\|C\circ Z\|\ge x\bigr)
\le (m+n)\exp\left(-\frac{x^2}{2\sigma^2}\right).
$$

Division by zero is taken to give zero, so the bound is $m+n$ when $\sigma^2=0$. This includes the case of no rows or no columns: the sums over the empty index set are zero.

## Sources

- Heather A. Harrington, Kenneth L. Ho and Nicolette Meshkat, "A Parameter-Free Model Comparison Test Using Differential Algebra", *Complexity* 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>. Preprint version: arXiv:1603.09730v1 (2016), Section 4.1 (independence assumption) and Theorem 4.1.
- J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12 (2012), arXiv:1004.4389v7, Section 4.3, equation (4.3).
