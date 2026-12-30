# Demmel's scaled eigenvalue condition for Cholesky factorization

Let $n,p$ be natural numbers, $u=2^{-p}$ and $(n+1)u<1/2$. Put $\gamma=\gamma_{n+1}=(n+1)u/(1-(n+1)u)$. For a real symmetric positive definite matrix $A=(a_{ij})$ of order $n$, set

$$
D=\operatorname{diag}(\sqrt{a_{11}},\ldots,\sqrt{a_{nn}}),\qquad H=D^{-1}AD^{-1}.
$$

Assume that every real eigenvalue $\mu$ of $H$ satisfies

$$
\mu>\frac{n\gamma}{1-\gamma}.
$$

Then Cholesky factorization of $A$ without pivoting completes with all pivots positive. Specifically, let $\mathrm{fl}$ round to nearest with ties to even in binary with a $p$-bit significand and unbounded exponent. There exists a real upper triangular matrix $\hat R=(\hat r_{ij})$ of order $n$ with the following property. For $1\le i\le j\le n$, obtain $s_{ij}$ by starting at $a_{ij}$ and subtracting $\mathrm{fl}(\hat r_{ki}\hat r_{kj})$ for $k=1,\ldots,i-1$ in order, rounding each subtraction with $\mathrm{fl}$. Then

$$
s_{jj}>0,\qquad \hat r_{jj}=\mathrm{fl}(\sqrt{s_{jj}}),\qquad
\hat r_{ij}=\mathrm{fl}(s_{ij}/\hat r_{ii})\quad(i<j).
$$

For $n=0$ there are no eigenvalues to test and the factor is empty.

## Sources

- [J. Demmel, *On Floating Point Errors in Cholesky*, LAPACK Working Note 14, October 1989](https://www.netlib.org/lapack/lawnspdf/lawn14.pdf), Lemma 2.1, pp. 2–3, and Theorem 3.2, p. 6: the scaled criterion. The note gives a different threshold, $\varepsilon(n^2+n)/(1-(n-1)\varepsilon)$ for machine precision $\varepsilon$. It does not establish the exact bound above in this arithmetic.
- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 10, Theorem 10.7, pp. 196–201 (not read; unverified).
- [J. H. Wilkinson, *A priori error analysis of algebraic processes*, Proceedings of the International Congress of Mathematicians (Moscow, 1966), Mir, 1968](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1966.1/ICM1966.1.ocr.pdf), §3, (3.1)–(3.3), p. 631: the computation, with the factor transposed here.
