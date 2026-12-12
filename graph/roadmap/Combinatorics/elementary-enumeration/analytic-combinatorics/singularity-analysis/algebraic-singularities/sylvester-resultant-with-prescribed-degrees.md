# Sylvester resultant with prescribed degrees

Let $R$ be a commutative ring, let $f,g\in R[X]$ and let $m,n\ge0$ be integers. The *resultant of $f$ and $g$ with prescribed degrees $m$ and $n$* is

$$\operatorname{Res}_{m,n}(f,g)=\det S_{m,n}(f,g),$$

where the Sylvester matrix $S_{m,n}(f,g)$ is the $(m+n)\times(m+n)$ matrix over $R$, with rows and columns indexed by $0,\dots,m+n-1$, whose entry in row $i$ and column $j$ is

- for $0\le j<m$: the coefficient of $X^{i-j}$ in $g$ if $j\le i\le j+n$, and $0$ otherwise;
- for $j=m+k$ with $0\le k<n$: the coefficient of $X^{i-k}$ in $f$ if $k\le i\le k+m$, and $0$ otherwise.

The integers $m$ and $n$ need not be the degrees of $f$ and $g$: coefficients beyond the degree are $0$, so $m$ and $n$ fix only the size of the matrix. When they are not given, they are the degrees of $f$ and $g$, the zero polynomial being given degree $0$. For $m=n=0$ the matrix is empty and $\operatorname{Res}_{0,0}(f,g)=1$; Flajolet and Sedgewick do not treat this case, and the pages that use their properties of the resultant assume $m+n\ge1$.

For $P=\sum_{j=0}^{\ell}a_jx^{\ell-j}$ and $Q=\sum_{k=0}^{m}b_kx^{m-k}$, Flajolet and Sedgewick's Sylvester determinant (1) of order $\ell+m$, whose first $m$ rows hold $a_0,\dots,a_\ell$ and whose last $\ell$ rows hold $b_0,\dots,b_m$, is the determinant of the matrix obtained from $S_{\ell,m}(P,Q)$ by transposing it and reversing the order of its rows and of its columns. It is therefore $\operatorname{Res}_{\ell,m}(P,Q)$ (derived here).

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.resultant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L131 "Polynomial.resultant"), with the Sylvester matrix [Polynomial.sylvester](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L51 "Polynomial.sylvester").
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants", the Sylvester determinant (1) and the sentence after it, printed p. 739. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
