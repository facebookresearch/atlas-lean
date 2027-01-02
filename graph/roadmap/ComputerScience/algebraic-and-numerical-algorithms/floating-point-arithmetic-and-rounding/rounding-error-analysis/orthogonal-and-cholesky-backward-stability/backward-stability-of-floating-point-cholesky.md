# Backward stability of floating-point Cholesky factorization

Let $n,p$ be natural numbers and $A=(a_{ij})$ a real symmetric positive definite $n\times n$ matrix. Write $u=2^{-p}$ and $\gamma=\gamma_{n+1}=(n+1)u/(1-(n+1)u)$. Suppose $(n+1)u<1/2$. Write $\mathrm{fl}$ for binary rounding to nearest with ties to even, a $p$-bit significand and unbounded exponent.

Suppose Cholesky factorization without pivoting completes with a real upper triangular factor $\hat R=(\hat r_{ij})$ of order $n$. More precisely, for $1\le i\le j\le n$, start with $s_{ij}=a_{ij}$ and, for $k=1,\ldots,i-1$ in order, replace it by

$$
\mathrm{fl}\bigl(s_{ij}-\mathrm{fl}(\hat r_{ki}\hat r_{kj})\bigr).
$$

The final values satisfy

$$
s_{jj}>0,\qquad \hat r_{jj}=\mathrm{fl}(\sqrt{s_{jj}}),\qquad
\hat r_{ij}=\mathrm{fl}(s_{ij}/\hat r_{ii})\quad(i<j).
$$

Then $0<\gamma<1$ and there is a real symmetric $n\times n$ matrix $\Delta A$ such that

$$
\hat R^T\hat R=A+\Delta A,\qquad |\Delta A|\le\gamma |\hat R^T|\,|\hat R|,
$$

where absolute values and comparison are entrywise. Each column satisfies

$$
\sum_{k=1}^n \hat r_{ki}^2\le \frac{a_{ii}}{1-\gamma}.
$$

With $\|\cdot\|_F$ the Frobenius norm, $\|\cdot\|_2$ the Euclidean operator norm and $\operatorname{tr}$ the trace, the growth and backward error bounds are

$$
\bigl\| |\hat R^T|\,|\hat R| \bigr\|_F
\le \frac{\operatorname{tr}(A)}{1-\gamma}
\le \frac{n}{1-\gamma}\|A\|_2,
$$

$$
\|\Delta A\|_2\le \frac{\gamma}{1-\gamma}\operatorname{tr}(A)
\le \frac{n\gamma}{1-\gamma}\|A\|_2.
$$

For $n=0$ there are no pivots or columns, and the matrices are empty.

## Sufficient conditions for completion

- [Demmel's scaled eigenvalue condition for Cholesky factorization](demmel-scaled-cholesky-condition.md)
- [Wilkinson's condition number bound for Cholesky factorization](wilkinson-cholesky-condition.md)

## Background

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Existence and uniqueness of the Cholesky factorization](../../../../../LinearAlgebra/matrix-decompositions/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)

## Sources

- [N. J. Higham, *Analysis of the Cholesky Decomposition of a Semi-definite Matrix*, MIMS EPrint 2008.56 (1990)](https://eprints.maths.manchester.ac.uk/1101/2/high90c.pdf), Lemma 3.1 and (3.5)–(3.6), pp. 8–9 of the EPrint: entrywise error estimates for completed steps with floating-point input. The target also covers arbitrary real entries and asks for the column and norm bounds above. The EPrint is a reprint, with its own page numbers, of the chapter in M. G. Cox and S. J. Hammarling (eds.), *Reliable Numerical Computation*, Oxford University Press, 1990, pp. 161–185 (not read; unverified).
- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 10, Theorems 10.3 and 10.5, pp. 196–201 (not read; unverified).
- [J. H. Wilkinson, *A priori error analysis of algebraic processes*, Proceedings of the International Congress of Mathematicians (Moscow, 1966), Mir, 1968](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1966.1/ICM1966.1.ocr.pdf), §3, (3.1)–(3.3), p. 631: the computation, with the factor transposed here.
