# Rescaling the column blocks of the subresultant matrix

**Lemma (Brown–Traub, §5, determinant (4)).** Let $R$ be an integral domain and let $f,g\in R[x]$ have positive degrees $m,n$, respectively. Write $f(x)=\sum_{k=0}^{m} f_k x^{m-k}$ and $g(x)=\sum_{k=0}^{n} g_k x^{n-k}$, taking $f_k=0$ for $k\notin\{0,\dots,m\}$ and $g_k=0$ for $k\notin\{0,\dots,n\}$. For an integer $0\le d<\min(m,n)$, put $N=m+n-2d$. Define $M_d(f,g)=[A\mid B]\in (R[x])^{N\times N}$ as follows. For $1\le \ell\le n-d$, the entries of the $N\times(n-d)$ block $A$ are

$$
A_{i,\ell}=\begin{cases}
f_{i-\ell} & 1\le i<N,\\
x^{n-d-\ell}f & i=N.
\end{cases}
$$

For $1\le k\le m-d$, the entries of the $N\times(m-d)$ block $B$ are

$$
B_{i,k}=\begin{cases}
g_{i-k} & 1\le i<N,\\
x^{m-d-k}g & i=N.
\end{cases}
$$

In this convention the order-$d$ subresultant is $S_d(f,g)=\det M_d(f,g)$. For nonzero $a,b\in R$,

$$
M_d(af,bg)=[aA\mid bB].
$$

The leading coefficients $af_0$ and $bg_0$ are nonzero, so the degrees and the column shifts do not change. Replacing $f$ by $af$ multiplies both the coefficient entries and the last-row entries of $A$ by $a$; replacing $g$ by $bg$ multiplies the corresponding entries of $B$ by $b$. Brown and Traub work over a unique factorization domain in §3, p. 506, but the block identity uses no factorization.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506 (coefficient domain); §5, pp. 507–508, (4) (matrix); p. 510, proof of Lemma 1 immediately after (17) (column blocks); p. 511, proof of Lemma 2, (25) (input scaling).
