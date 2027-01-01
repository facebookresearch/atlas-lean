# Eigenvalue counts across separated disc groups

Let $A$ be an $n\times n$ complex matrix with $n\ge 1$. Use the [diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md) $A(t)$, $0\le t\le 1$, and split the original row discs into two nonempty groups indexed by $I\subseteq\{1,\ldots,n\}$ and its complement. Write $U$ and $V$ for their respective unions. Suppose $|u-v|\ge\eta$ for all $u\in U$ and $v\in V$, where $\eta>0$.

Let $N(t)$ count the eigenvalues of $A(t)$ in the fixed set $U$, with algebraic multiplicity. For $s,t\in[0,1]$, suppose the eigenvalues of $A(s)$ and $A(t)$, listed with those multiplicities, can be paired so that each pair is at distance strictly less than $\eta$. Then $N(s)=N(t)$.

The count $N$ is locally constant on $[0,1]$. At the diagonal matrix $A(0)$ it is $N(0)=|I|$, counting the diagonal entries by index even when some coincide.

## Depends on

- [Gerschgorin discs along the diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)

## Proof depends on

- [Eigenvalue multisets depend continuously on the matrix](eigenvalue-multisets-depend-continuously-on-the-matrix.md)

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
