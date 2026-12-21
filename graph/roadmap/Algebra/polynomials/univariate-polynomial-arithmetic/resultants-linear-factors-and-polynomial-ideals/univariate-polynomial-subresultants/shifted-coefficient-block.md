# The shifted coefficient block for a subresultant

Let $R$ be a commutative ring with identity. Write $f=\sum_{i=0}^{m}a_iX^i$ and $g=\sum_{i=0}^{n}b_iX^i$ in $R[X]$, where $m,n$ are nonnegative integers and $a_m,b_n$ are nonzero. Set $a_i=0$ for $i<0$ or $i>m$ and $b_i=0$ for $i<0$ or $i>n$. Take an integer $0\le d<\min(m,n)$, also allowing $d=\min(m,n)$ when $m\ne n$. Put $N=m+n-2d$ and $L=m+n-d-1$.

The order-$d$ shifted coefficient block is the $N\times(N-1)$ matrix over $R$ whose columns are indexed by $k=L,L-1,\ldots,d+1$ in that order. Its first $n-d$ rows correspond to $X^sf$ for $s=n-d-1,\ldots,0$, in decreasing order, with entry $a_{k-s}$ in column $k$. Its next $m-d$ rows correspond to $X^tg$ for $t=m-d-1,\ldots,0$, in decreasing order, with entry $b_{k-t}$ in column $k$. A row block of size zero is empty, and for $N=1$ the matrix has no columns.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

None.

## Sources

- Carlos D’Andrea, Hoon Hong, Teresa Krick, and Agnes Szanto, “An Elementary Proof of Sylvester’s Double Sums for Subresultants,” Journal of Symbolic Computation 42 (2007), 290–297, doi:10.1016/j.jsc.2006.09.003; arXiv:math/0604418v2, §2, p. 2, formula (1).
