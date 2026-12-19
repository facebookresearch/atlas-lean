# Triangular change of basis for a Hermite Wronskian

**Lemma (Grosu and Grosu, Lemma 3.1).** Let $\lambda=(\lambda_1,\ldots,\lambda_r)$ be a partition of $n\ge 0$ in weakly decreasing order. Write $d_i=\lambda_{r+1-i}+i-1$ for $1\le i\le r$, and let $\mathrm{He}_\lambda$ be the Wronskian of the monic probabilists’ Hermite polynomials $\mathrm{He}_{d_1},\ldots,\mathrm{He}_{d_r}$ divided by $\prod_{i<j}(d_j-d_i)$. The derivative orders are $0,\ldots,r-1$, and the empty determinant and empty product are $1$. Write

$$
\mathrm{He}_\lambda(x)=\sum_{j=0}^{\lfloor n/2\rfloor}a_j x^{n-2j}.
$$

Then $\mathrm{He}_\lambda(x)=\sum_{k=0}^{\lfloor n/2\rfloor}b_k\mathrm{He}_{n-2k}(x)$, where for $0\le k\le\lfloor n/2\rfloor$,

$$
b_k=\sum_{j=0}^{k}\frac{(n-2j)!}{2^{k-j}(k-j)!(n-2k)!}\,a_j.
$$

## Depends on

- [The probabilists’ Hermite polynomials](../../../../orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md) fixes the basis and the normalization of the polynomial inputs.
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md) gives the determinant in the statement.

## Proof depends on

- [Monomial coefficients of a Hermite Wronskian](monomial-coefficients.md) shows that the only powers needed are $x^{n-2j}$.
- [Monomials in the probabilists’ Hermite basis](monomials-in-hermite-basis.md) expands each $x^{n-2j}$; only indices $j\le k$ contribute to $\mathrm{He}_{n-2k}$.

## Sources

- Codruţ Grosu and Corina Grosu, [*The expansion of Wronskian Hermite polynomials in the Hermite basis*](https://doi.org/10.3842/SIGMA.2021.003), *SIGMA* **17** (2021), Paper 003, 14 pp. Definition 1.1 (p. 2) for the normalized determinant; §3, opening paragraph and Lemma 3.1 with its proof (p. 6) for parity and the change of basis.
