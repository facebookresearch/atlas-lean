# Falling-factorial factorization of the monomial Wronskian

**Lemma (Bostan–Dumas, proof of Lemma 1, arXiv v1, p. 2).** Let $K$ be a field of characteristic zero, let $n\ge 1$, and let $f_i=a_iX^{d_i}$ for $1\le i\le n$, where $a_i\in K$ and the nonnegative integers $d_i$ are pairwise distinct. Let $W(f_1,\ldots,f_n)$ be the determinant with the $k$th ordinary formal derivative of $f_i$ in row $k+1$, column $i$, for $0\le k<n$; the derivative of order zero is $f_i$ itself.

Let $D$ be the $n\times n$ matrix over $K$ whose entry in row $k+1$, column $i$ is the falling factorial $(d_i)_k=\prod_{r=0}^{k-1}(d_i-r)$, with each subtraction performed in $K$ and the empty product equal to $1$. Then in $K[X]$,

$$
W(f_1,\ldots,f_n)=\left(\prod_{i=1}^n a_i\right)X^{\sum_{i=1}^n d_i-\binom{n}{2}}\det D.
$$

## Depends on

- [Wronskian of a finite family of polynomials](polynomial-wronskian.md), for the determinant of the ordinary derivative matrix, written here with derivative orders indexing rows rather than columns.
- [Polynomials in one variable over a semiring](../polynomial-ring.md), for monomials in $K[X]$.

## Proof depends on

- [Comparing repeated ordinary differentiation with a Hasse derivative](../hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md) and [The Hasse derivative of a monomial](../hasse-derivatives-and-taylor-expansion/monomials.md), for obtaining the falling-factorial coefficients from the ordinary derivatives.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *American Mathematical Monthly* **117** (2010), no. 8, 722–727. See [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), p. 2, proof of Lemma 1, for the factorization leading to the matrix $D$.
