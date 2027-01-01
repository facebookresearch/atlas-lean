# Wilkinson's condition number bound for Cholesky factorization

Let $n,p$ be natural numbers and $u=2^{-p}$. Let $A=(a_{ij})$ be a real symmetric positive definite matrix of order $n$. Write $\|\cdot\|_2$ for the Euclidean operator norm and $\kappa_2(A)=\|A\|_2\|A^{-1}\|_2$. Suppose

$$
20 n^{3/2}\cdot 1.06\,u\,\kappa_2(A)\le 1.
$$

Then Cholesky factorization of $A$ without pivoting completes with all pivots positive. Specifically, let $\mathrm{fl}$ round to nearest with ties to even in binary with a $p$-bit significand and unbounded exponent. There exists a real upper triangular matrix $\hat R=(\hat r_{ij})$ of order $n$ with the following property. For $1\le i\le j\le n$, obtain $s_{ij}$ by starting at $a_{ij}$ and subtracting $\mathrm{fl}(\hat r_{ki}\hat r_{kj})$ for $k=1,\ldots,i-1$ in order, rounding each subtraction with $\mathrm{fl}$. Then

$$
s_{jj}>0,\qquad \hat r_{jj}=\mathrm{fl}(\sqrt{s_{jj}}),\qquad
\hat r_{ij}=\mathrm{fl}(s_{ij}/\hat r_{ii})\quad(i<j).
$$

For $n=0$ the factor is empty and there are no pivots to test.

## Sources

- [J. H. Wilkinson, *A priori error analysis of algebraic processes*, Proceedings of the International Congress of Mathematicians (Moscow, 1966), Mir, 1968](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1966.1/ICM1966.1.ocr.pdf), §2, (2.1)–(2.5), pp. 630–631, §3, (3.1)–(3.3), p. 631, and Theorem 2, (3.4), (3.6)–(3.7), p. 632. Wilkinson uses the transposed factor and the rounding error bound $2^{-t}$, with $2^{-t_1}=1.06\cdot 2^{-t}$; here $t=p$. The theorem assumes floating-point entries. The target allows arbitrary real entries.
