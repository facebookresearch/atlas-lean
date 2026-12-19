# Kostka coefficients in the Hermite expansion of a Wronskian

Let $\lambda=(\lambda_1,\ldots,\lambda_r)$ be a partition of $n\ge 0$, in weakly decreasing order. Use the monic probabilists’ Hermite polynomials, given by $\mathrm{He}_0=1$, $\mathrm{He}_1=x$ and $\mathrm{He}_{m+1}=x\mathrm{He}_m-m\mathrm{He}_{m-1}$ for $m\ge1$. Define the increasing indices and their Vandermonde product by

$$
d_i=\lambda_{r+1-i}+i-1\quad(1\le i\le r),\qquad
\Delta=\prod_{1\le i<j\le r}(d_j-d_i).
$$

In Definition 1.1 the normalized Wronskian is $\mathrm{He}_\lambda(x)=\operatorname{Wr}(\mathrm{He}_{d_1},\ldots,\mathrm{He}_{d_r})(x)/\Delta$, with derivative orders from $0$ to $r-1$. Put $H(\lambda)=\bigl(\prod_{i=1}^r d_i!\bigr)/\Delta=n!/\chi^\lambda(1)$, where $\chi^\lambda(1)$ is the degree of the irreducible character of $S_n$ indexed by $\lambda$. Empty products and the empty determinant are $1$.

For $0\le k\le\lfloor n/2\rfloor$, write $\mu^{(k)}=(2^k,1^{n-2k})$: this partition has $k$ parts equal to two and $n-2k$ parts equal to one. The Kostka number $K_{\lambda',\mu^{(k)}}$ counts fillings of the **conjugate diagram** $\lambda'$ with weight $\mu^{(k)}$. A label $j$ occurs $\mu^{(k)}_j$ times, entries weakly increase along rows, and they strictly increase down columns.

**Theorem (Grosu–Grosu).** The expansion in the ordinary Hermite basis is

$$
\mathrm{He}_\lambda(x)=\sum_{k=0}^{\lfloor n/2\rfloor}
\frac{H(\lambda)\,K_{\lambda',\mu^{(k)}}}{k!\,(n-2k)!}\,\mathrm{He}_{n-2k}(x).
$$

The Wronskian on the left uses $\lambda$; only the tableau shape in the coefficient is transposed.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md) gives the polynomial ring, here over the integers, containing the ordinary Hermite polynomials (`Polynomial.hermite`); [Wronskian of a finite family of polynomials](../polynomial-wronskian.md) gives their derivative determinant.
- [Conjugate partition](../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md) gives the shape $\lambda'$ by transposing rows and columns.
- [Semistandard Young tableau of skew shape](../../../../../Combinatorics/symmetric-functions-q-analogues/symmetric-functions-and-skew-young-tableaux/skew-semistandard-young-tableau.md), with empty inner shape, gives the row and column conditions for the tableaux counted at the specified weight.
- In the normalization $H(\lambda)$, the [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) at the identity is its dimension; for $n>0$, [Dimension of $V_\lambda$ from the Frobenius character formula](../../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/dimension-formula.md) gives the factorial and Vandermonde expression after reversing the shifted parts.
- [The probabilists’ Hermite polynomials](../../../../orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md)

## Proof depends on

- Theorem 1.2, recalled from Bonneux, Dunning and Stevens, expresses the monomial coefficients of the normalized Wronskian using the irreducible character indexed by $\lambda$ on permutations made up of transpositions and fixed points.
- Lemma 3.1 changes from powers of $x$ to the probabilists’ Hermite basis, giving a triangular sum for each new coefficient.
- Lemma 3.2 evaluates the resulting alternating binomial sum of character values as $2^kK_{\lambda',\mu^{(k)}}$, canceling the $2^k$ in the denominator from the change of basis.
- [Monomial coefficients of a Hermite Wronskian](monomial-coefficients.md)
- [Triangular change of basis for a Hermite Wronskian](triangular-hermite-basis-change.md)
- [Alternating character sums for Kostka numbers](alternating-character-sum.md)

## Expansion


Use the monomial coefficient formula and the triangular change of basis to express each Hermite coefficient as a multiple of an alternating character sum. The character-sum lemma evaluates that sum as $2^k$ times the Kostka number for the conjugate shape. The remaining proof dependencies to connect are the Frobenius character formula and the Schur expansion of products of elementary symmetric polynomials.

## Related results

- [Irreducibility of an equal-row Hermite Wronskian](https://github.com/facebookresearch/atlas-lean/blob/bf907199f8e1e320c09dccd11584f3f6a8623ddf/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/equal-row-hermite-wronskians/irreducibility-at-square-successors.md) treats a special partition shape and a factorization question rather than a basis expansion.
- [Factorization of a Hermite Wronskian at the origin](https://github.com/facebookresearch/atlas-lean/blob/cf1962400edd72e325af676c000f1db8ef91dc75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/hermite-wronskians-and-partition-cores/core-factorization.md) describes the power of $x$ at the origin and the remaining factor in $x^2$, not coefficients in the Hermite basis.

## Sources

- Codruţ Grosu and Corina Grosu, [*The expansion of Wronskian Hermite polynomials in the Hermite basis*](https://doi.org/10.3842/SIGMA.2021.003), *SIGMA* **17** (2021), Paper 003, 14 pp.; Zbl 1470.26020. Locators for [arXiv:2006.15534v2](https://arxiv.org/pdf/2006.15534v2): Definition 1.1 and Theorems 1.2–1.3 on p. 2; partitions, tableaux, Kostka numbers and (2.1) on pp. 3–4; Lemmas 3.1–3.2 and the proof in §3 on pp. 6–7.
- For the Lean normalization only: [`Polynomial.hermite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L47).
