# Sylvester resultant with prescribed degrees

Let $R$ be a commutative ring, let $f,g\in R[X]$ and let $m,n\ge0$ be integers. The *resultant of $f$ and $g$ with prescribed degrees $m$ and $n$* is

$$\operatorname{Res}_{m,n}(f,g)=\det S_{m,n}(f,g),$$

where the Sylvester matrix $S_{m,n}(f,g)$ is the $(m+n)\times(m+n)$ matrix over $R$, with rows and columns indexed by $0,\dots,m+n-1$, whose entry in row $i$ and column $j$ is

- for $0\le j<m$: the coefficient of $X^{i-j}$ in $g$ if $j\le i\le j+n$, and $0$ otherwise;
- for $j=m+k$ with $0\le k<n$: the coefficient of $X^{i-k}$ in $f$ if $k\le i\le k+m$, and $0$ otherwise.

The integers $m$ and $n$ need not be the degrees of $f$ and $g$: coefficients beyond the degree are $0$, so $m$ and $n$ fix only the size of the matrix. When they are not given, they are the degrees of $f$ and $g$, the zero polynomial being given degree $0$. For $m=n=0$ the matrix is empty and $\operatorname{Res}_{0,0}(f,g)=1$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.resultant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L131 "Polynomial.resultant"), with the Sylvester matrix [Polynomial.sylvester](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L51 "Polynomial.sylvester").
