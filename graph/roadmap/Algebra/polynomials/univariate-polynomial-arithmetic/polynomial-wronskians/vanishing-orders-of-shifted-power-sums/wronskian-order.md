# Order at zero of a Wronskian of shifted powers

Let $K$ be a field of characteristic zero, let $u,v\in K$ with $uv\ne0$, and let $\ell\ge1$. For $1\le j\le\ell$ take integers $\alpha_j,\beta_j\ge\ell$ and put

$$f_j(X)=X^{\alpha_j}(uX+v)^{\beta_j}\in K[X].$$

Suppose $f_1,\ldots,f_\ell$ are linearly independent over $K$. Their Wronskian is the determinant $W=\det(f_j^{(i)})_{0\le i<\ell,\,1\le j\le\ell}$, with ordinary formal derivatives in the rows, starting with derivative order zero. Then $W\ne0$ and

$$\operatorname{ord}_0(W)\le\sum_{j=1}^{\ell}\alpha_j.$$

For a nonzero polynomial $F$, $\operatorname{ord}_0(F)$ denotes the largest nonnegative integer $r$ for which $X^r$ divides $F$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md)

## Proof depends on

- [Leibniz rule for iterated derivations](../../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md), for the derivatives of each product $X^{\alpha_j}(uX+v)^{\beta_j}$.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant expansion, which bounds the degree of a determinant by the sum of the row degree bounds.
- By the characteristic-zero Wronskian criterion recalled in Proposition 2.3 (v2, p. 5), independence makes $W$ nonzero. In the proof of Lemma 2.5 (p. 6), extracting powers of $X$ and $uX+v$ from the columns and rows leaves a nonzero determinant whose row $i$ has entries of degree at most $i$. Its degree is at most $\binom{\ell}{2}$, and the extracted factor has order $\sum_j\alpha_j-\binom{\ell}{2}$ at zero because $v\ne0$.

## Expansion

Formalize Lemma 2.5 (v2, p. 6) with the nonvanishing criterion of Proposition 2.3 and the row and column factors used in its proof.

## Related results

- [Wronskian of a family of monomials](https://github.com/facebookresearch/atlas-lean/blob/7fd83945c53b3a77d0a0483a1e934fd63427c535/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/wronskian-of-a-family-of-monomials.md)
- [An independent family of formal power series has a nonzero generalized Wronskian](https://github.com/facebookresearch/atlas-lean/blob/e6c748df337d38e2b3e299df2181e1f70cb59316/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/generalized-wronskians-of-formal-power-series/independence-gives-a-nonzero-wronskian.md), for a nonvanishing criterion using generalized Wronskians rather than this valuation estimate.

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* 104 (2021), 183–206. Locators in the authors’ [arXiv:1311.5694v2](https://arxiv.org/abs/1311.5694v2): §2.1, Definition 2.2 and Proposition 2.3, p. 5; Lemma 2.5 and proof, p. 6.
