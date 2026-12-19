# Monomial coefficients of a Hermite Wronskian

**Theorem (Bonneux, Dunning and Stevens, as recalled by Grosu and Grosu).** Let $\lambda=(\lambda_1,\ldots,\lambda_r)$ be a partition of $n\ge 0$ in weakly decreasing order. Set $d_i=\lambda_{r+1-i}+i-1$ for $1\le i\le r$ and $\Delta=\prod_{i<j}(d_j-d_i)$. For the monic probabilists’ Hermite polynomials $\mathrm{He}_m$, define

$$
\mathrm{He}_\lambda(x)=\frac{\operatorname{Wr}(\mathrm{He}_{d_1},\ldots,\mathrm{He}_{d_r})(x)}{\Delta},\qquad H(\lambda)=\frac{\prod_{i=1}^r d_i!}{\Delta},
$$

where the Wronskian uses derivative orders $0,\ldots,r-1$. Empty products and the empty determinant are $1$. If $\chi^\lambda(2^j1^{n-2j})$ denotes the value of the irreducible character of $S_n$ indexed by $\lambda$ on a permutation with $j$ disjoint transpositions and $n-2j$ fixed points, then

$$
\mathrm{He}_\lambda(x)=\sum_{j=0}^{\lfloor n/2\rfloor}\frac{(-1)^j H(\lambda)\,\chi^\lambda(2^j1^{n-2j})}{2^j j!(n-2j)!}\,x^{n-2j}.
$$

## Depends on

- [The probabilists’ Hermite polynomials](../../../../orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md) specifies the ordinary polynomials in the determinant.
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md) gives the derivative determinant before normalization.
- [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) gives the class function evaluated on the indicated permutations.

## Sources

- Codruţ Grosu and Corina Grosu, [*The expansion of Wronskian Hermite polynomials in the Hermite basis*](https://doi.org/10.3842/SIGMA.2021.003), *SIGMA* **17** (2021), Paper 003, 14 pp. Definition 1.1 and Theorem 1.2 (p. 2; the latter cites Bonneux, Dunning and Stevens, [3, Theorem 2]); equation (2.1) (p. 4) for the factorial expression for $H(\lambda)$.
