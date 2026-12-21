# Normalized equal-row Hermite remainder

Let $n\ge 1$ be an integer. Use the probabilists’ Hermite polynomials in $\mathbb Z[x]$, given by $\mathrm{He}_0=1$, $\mathrm{He}_1=x$, and $\mathrm{He}_{k+1}=x\mathrm{He}_k-k\mathrm{He}_{k-1}$ for integers $k\ge 1$. For the partition $(n,n)$ of $2n$, the increasing Hermite degree indices are $n,n+1$. With primes denoting formal derivatives, the Wronskian is

$$
\operatorname{Wr}(\mathrm{He}_n,\mathrm{He}_{n+1})(x)=\begin{vmatrix}\mathrm{He}_n(x)&\mathrm{He}_{n+1}(x)\\\mathrm{He}'_n(x)&\mathrm{He}'_{n+1}(x)\end{vmatrix}.
$$

The normalized Hermite Wronskian is $\mathrm{He}_{(n,n)}(x)=\operatorname{Wr}(\mathrm{He}_n,\mathrm{He}_{n+1})(x)/\Delta(n,n+1)$, where the two-index Vandermonde factor is $\Delta(a,b)=b-a$, so $\Delta(n,n+1)=1$. The remainder convention writes $\mathrm{He}_{(n,n)}(x)=x^{d(d+1)/2}R_{(n,n)}(x)$ with $R_{(n,n)}(0)\ne 0$, where $d$ is the number of odd indices minus the number of even indices. The two indices have opposite parity, so $d=0$. Hence the remainder in the original variable $x$ is

$$
R_{(n,n)}(x)=\operatorname{Wr}(\mathrm{He}_n,\mathrm{He}_{n+1})(x)=\mathrm{He}_n(x)\mathrm{He}'_{n+1}(x)-\mathrm{He}'_n(x)\mathrm{He}_{n+1}(x).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Integer partition as a list of row lengths](../../../../../Combinatorics/tilings-board-placements/tilings-of-the-symmetric-group-by-transpositions/partition-shape.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md)

## Proof depends on

None.

## Sources

- Codruţ Grosu and Corina Grosu, "The irreducibility of some Wronskian Hermite polynomials", Indagationes Mathematicae (N.S.) 32 (2021), 456–497, doi:10.1016/j.indag.2020.12.004; arXiv:2007.00065v1, Definition 1 and remainder convention, p. 2; §6, proofs of Lemmas 34 and 37, pp. 19 and 21.
